import CliffordMachine.States
import CliffordMachine.Packed

/-!
# The tableau against the full state vector

The naive simulator keeps all `2^n` amplitudes. A gate multiplies them by its unitary. A measurement of qubit
`a` gives `c` with probability `‖P ψ‖² / ‖ψ‖²` and leaves `P ψ`, where `P` erases the amplitudes of the
strings with `b a ≠ c` (`collapse`). Nothing in that description mentions Paulis or tableaus.

The machine keeps `2n` rows and tosses one fair coin per measurement. The two agree:

* **the same distribution** (`born_eq_machine`): every list of outcomes has the same probability, for every
  circuit of Clifford gates and `Z` measurements, even when later steps are chosen from earlier outcomes;
* **counted on the actual runs** (`born_eq_count`, `born_eq_countW`): for a fixed circuit the naive
  probability is the fraction of coin strings on which `run`, or the packed `runW`, prints those outcomes;
* **the same state** (`run_state`): the tableau at the end is right about the collapsed vector, and no other
  vector fits it, up to a scalar (`Tracks.unique`).

Both start from `|0…0⟩`. `T` is not a gate here, and an arbitrary input vector has no tableau.
-/

namespace CliffordMachine

open Finset Matrix Sum

variable {n : ℕ}

/-! ## The naive simulator -/

/-- The squared length of a vector. -/
noncomputable def len2 (ψ : State n) : ℝ := ∑ b, Complex.normSq (ψ b)

/-- What is left after qubit `a` read `c`: the amplitudes of the other strings are erased. -/
def collapse (a : Fin n) (c : ZMod 2) (ψ : State n) : State n := fun b => if b a = c then ψ b else 0

/-- A circuit whose later steps may depend on earlier outcomes. -/
inductive Circuit (n : ℕ) where
  /-- Stop. -/
  | done
  /-- Apply a gate and go on. -/
  | gate (G : Gate n) (C : Circuit n)
  /-- Measure `Z_a` and go on with the circuit chosen by the outcome. -/
  | measure (a : Fin n) (C : ZMod 2 → Circuit n)

/-- **The naive simulator**: the probability that the circuit prints these outcomes, by Born's rule on the full
vector. The vector is not renormalized; the rule divides by its length instead (`born_smul`). -/
noncomputable def born : Circuit n → State n → List (ZMod 2) → ℝ
  | .done, _, s => if s = [] then 1 else 0
  | .gate G C, ψ, s => born C (G.matC *ᵥ ψ) s
  | .measure _ _, _, [] => 0
  | .measure a C, ψ, c :: s => len2 (collapse a c ψ) / len2 ψ * born (C c) (collapse a c ψ) s

/-- **The machine**: the probability that the tableau prints these outcomes, with one fair coin `d` handed to
`measureZ` at each measurement. -/
noncomputable def machine : Circuit n → Tableau n → List (ZMod 2) → ℝ
  | .done, _, s => if s = [] then 1 else 0
  | .gate G C, T, s => machine C (T.act G) s
  | .measure _ _, _, [] => 0
  | .measure a C, T, c :: s =>
    ∑ d : ZMod 2, 1 / 2 * if (measureZ T a d).2 = c then machine (C c) (measureZ T a d).1 s else 0

/-! ## Lengths -/

theorem len2_eq (ψ : State n) : (len2 ψ : ℂ) = star ψ ⬝ᵥ ψ := by
  simp only [len2, Complex.ofReal_sum, dotProduct, Pi.star_apply]
  exact sum_congr rfl fun b _ => Complex.normSq_eq_conj_mul_self

theorem len2_eq_zero {ψ : State n} : len2 ψ = 0 ↔ ψ = 0 := by
  rw [len2, sum_eq_zero_iff_of_nonneg fun b _ => Complex.normSq_nonneg _]
  simp [funext_iff]

theorem len2_smul (z : ℂ) (ψ : State n) : len2 (z • ψ) = Complex.normSq z * len2 ψ := by
  simp [len2, mul_sum]

/-- Gates keep the length. -/
theorem len2_gate (G : Gate n) (ψ : State n) : len2 (G.matC *ᵥ ψ) = len2 ψ := by
  have hu : G.matCᴴ * G.matC = 1 := mul_eq_one_comm.1 (matC_unitary G)
  apply Complex.ofReal_injective
  rw [len2_eq, len2_eq, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hu,
    Matrix.one_mulVec]

theorem gate_ne_zero (G : Gate n) {ψ : State n} (h : ψ ≠ 0) : G.matC *ᵥ ψ ≠ 0 := fun h0 =>
  h (len2_eq_zero.1 (by rw [← len2_gate G, h0]; exact len2_eq_zero.2 rfl))

/-- The two outcomes share the length between them. -/
theorem len2_collapse_add (a : Fin n) (c : ZMod 2) (ψ : State n) :
    len2 (collapse a c ψ) + len2 (collapse a (c + 1) ψ) = len2 ψ := by
  simp only [len2, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  rcases (by decide : ∀ x c : ZMod 2, (x = c ∧ x ≠ c + 1) ∨ (x ≠ c ∧ x = c + 1)) (b a) c with
    ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp [collapse, h, h']

/-- Scaling the vector changes no probability, so there is no need to renormalize. -/
theorem born_smul (C : Circuit n) {z : ℂ} (hz : z ≠ 0) (ψ : State n) (s : List (ZMod 2)) :
    born C (z • ψ) s = born C ψ s := by
  induction C generalizing ψ s with
  | done => rfl
  | gate G C ih => rw [born, born, Matrix.mulVec_smul, ih]
  | measure a C ih =>
    cases s with
    | nil => rfl
    | cons c s =>
      have hc : collapse a c (z • ψ) = z • collapse a c ψ := by
        funext b; simp [collapse]
      rw [born, born, hc, ih, len2_smul, len2_smul,
        mul_div_mul_left _ _ (by simpa using hz : Complex.normSq z ≠ 0)]

/-! ## Erasing amplitudes is the projection of `States.lean` -/

theorem zRow_mulVec (a : Fin n) (c : ZMod 2) (ψ : State n) (b : Fin n → ZMod 2) :
    ((zRow a c).mat *ᵥ ψ) b = cx (iu (dbl (c + b a))) * ψ b := by
  have hd : (zRow a c).mat = Matrix.diagonal fun b => cx (iu (dbl (c + b a))) := by
    ext1 e b
    simp only [Row.mat, decodeC, decode, Matrix.map_apply, Matrix.smul_apply, tensor_apply, Row.toPauli,
      zRow, smul_eq_mul]
    by_cases h : e = b
    · subst h
      rw [Matrix.diagonal_apply_eq, prod_split1 a, prod_eq_one fun j hj => by
        rw [Pi.single_eq_of_ne (ne_of_mem_erase hj)]; exact (by decide : ∀ x, σ 0 x x = 1) _,
        Pi.single_eq_same, mul_one]
      exact congrArg cx ((by decide : ∀ c x, iu (dbl c) * σ (0, 1) x x = iu (dbl (c + x))) c (e a))
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 h
      rw [Matrix.diagonal_apply_ne _ h, prod_eq_zero (mem_univ j), mul_zero, map_zero]
      by_cases hi : j = a
      · subst hi; rw [Pi.single_eq_same]
        simp [σ, hj]
      · rw [Pi.single_eq_of_ne hi]
        simp [σ, hj]
  rw [hd, Matrix.mulVec_diagonal]

theorem project_eq (a : Fin n) (c : ZMod 2) (ψ : State n) : project a c ψ = (2 : ℂ) • collapse a c ψ := by
  funext b
  rw [project, Pi.add_apply, zRow_mulVec, Pi.smul_apply, collapse, smul_eq_mul]
  by_cases h : b a = c
  · rw [if_pos h, h, two_smul_bit, map_zero, iu_zero, map_one]; ring
  · rw [if_neg h, (by decide : ∀ x c : ZMod 2, x ≠ c → iu (dbl (c + x)) = -1) _ _ h, map_neg, map_one]
    ring

theorem Row.Fixes.smul {P : Row n} {ψ : State n} (h : P.Fixes ψ) (z : ℂ) : P.Fixes (z • ψ) := by
  rw [Row.Fixes, Matrix.mulVec_smul, h]

theorem collapse_eq (a : Fin n) (c : ZMod 2) (ψ : State n) :
    collapse a c ψ = (2 : ℂ)⁻¹ • project a c ψ := by
  rw [project_eq, smul_smul]; norm_num

/-! ## One measurement -/

/-- Random case: each outcome takes half the length. -/
theorem Tracks.len2_random {T : Tableau n} {ψ : State n} (h : Tracks T ψ) (a p : Fin n)
    (hp : (T (inr p)).x a = 1) (c : ZMod 2) : len2 (collapse a c ψ) = len2 ψ / 2 := by
  have he : len2 (project a (c + 1) ψ) = len2 (project a c ψ) :=
    Complex.ofReal_injective (by rw [len2_eq, len2_eq]; exact random_equal h a p hp c)
  rw [project_eq, project_eq, len2_smul, len2_smul] at he
  have := mul_left_cancel₀ (by simp : Complex.normSq 2 ≠ 0) he
  linarith [len2_collapse_add a c ψ]

/-- Deterministic case: the outcome of the scratch row keeps the whole vector. -/
theorem Tracks.collapse_det {T : Tableau n} {ψ : State n} (hT : Valid T) (h : Tracks T ψ) (a : Fin n)
    (hd : ∀ p, (T (inr p)).x a = 0) : collapse a (scratch T a).r ψ = ψ := by
  rw [collapse_eq, project, h.deterministic hT a hd, ← two_smul ℂ ψ, smul_smul]; norm_num

/-- And the other outcome keeps nothing. -/
theorem collapse_ne {a : Fin n} {r c : ZMod 2} {ψ : State n} (h : collapse a r ψ = ψ) (hc : r ≠ c) :
    collapse a c ψ = 0 := by
  rw [← h]; funext b
  by_cases hb : b a = c
  · simp [collapse, hb, Ne.symm hc]
  · simp [collapse, hb]

/-- Whatever the coin, the new tableau is right about the vector collapsed to the outcome it printed, and that
vector is not zero. -/
theorem Tracks.measureZ {T : Tableau n} {ψ : State n} (hT : Valid T) (h : Tracks T ψ) (h0 : ψ ≠ 0)
    (a : Fin n) (d : ZMod 2) :
    Tracks (measureZ T a d).1 (collapse a (measureZ T a d).2 ψ) ∧ collapse a (measureZ T a d).2 ψ ≠ 0 := by
  cases hp : pivot T a with
  | none =>
    simp only [CliffordMachine.measureZ, hp, h.collapse_det hT a (pivot_none hp)]
    exact ⟨h, h0⟩
  | some p =>
    simp only [CliffordMachine.measureZ, hp]
    refine ⟨fun i => ?_, fun hz => h0 (len2_eq_zero.1 ?_)⟩
    · rw [collapse_eq]; exact (h.random hT a p (pivot_some hp) d i).smul _
    · have := h.len2_random a p (pivot_some hp) d
      rw [hz, len2_eq_zero.2 rfl] at this
      linarith

/-! ## The same distribution -/

/-- From any tableau that is right about a nonzero vector, the machine and the naive simulator print every list
of outcomes with the same probability. -/
theorem Tracks.born_eq (C : Circuit n) {T : Tableau n} {ψ : State n} (hT : Valid T) (h : Tracks T ψ)
    (h0 : ψ ≠ 0) (s : List (ZMod 2)) : born C ψ s = machine C T s := by
  induction C generalizing T ψ s with
  | done => rfl
  | gate G C ih => exact ih (hT.act G) (h.act G) (gate_ne_zero G h0) s
  | measure a C ih =>
    cases s with
    | nil => rfl
    | cons c s =>
      have hl : len2 ψ ≠ 0 := fun e => h0 (len2_eq_zero.1 e)
      have hm := fun d => h.measureZ hT h0 a d
      have hv := fun d => hT.measureZ a d
      rw [born, machine]
      cases hp : pivot T a with
      | none =>
        simp only [CliffordMachine.measureZ, hp] at hm hv ⊢
        rw [sum_const, card_univ, ZMod.card]
        have hk := h.collapse_det hT a (pivot_none hp)
        by_cases hc : (scratch T a).r = c
        · subst hc
          rw [if_pos rfl, hk, div_self hl, ih _ hT h h0]
          simp
        · rw [if_neg hc, collapse_ne hk hc, len2_eq_zero.2 rfl]; simp
      | some p =>
        simp only [CliffordMachine.measureZ, hp] at hm hv ⊢
        rw [sum_eq_single c (fun d _ hd => by rw [if_neg hd, mul_zero]) (by simp), if_pos rfl,
          h.len2_random a p (pivot_some hp) c, ih c (hv c) (hm c).1 (hm c).2]
        field_simp

theorem ket0_ne_zero : (ket0 : State n) ≠ 0 := fun h => by
  have := congrFun h 0
  simp [ket0] at this

/-- **The machine is the naive simulator**: started from `|0…0⟩`, every circuit of Clifford gates and
measurements, adaptive ones included, prints every list of outcomes with the probability Born's rule gives on
all `2^n` amplitudes. -/
theorem born_eq_machine (C : Circuit n) (s : List (ZMod 2)) : born C ket0 s = machine C init s :=
  tracks_init.born_eq C valid_init ket0_ne_zero s

/-! ## Counted on the runs -/

/-- A fixed circuit, forgetting the coins written in it. -/
def Circuit.ofOps : List (Op n) → Circuit n
  | [] => .done
  | .gate G :: l => .gate G (ofOps l)
  | .measure a _ :: l => .measure a fun _ => ofOps l

/-- The same circuit with every choice of coins, each once. -/
def coins : List (Op n) → List (List (Op n))
  | [] => [[]]
  | .gate G :: l => (coins l).map (.gate G :: ·)
  | .measure a _ :: l => (coins l).map (.measure a 0 :: ·) ++ (coins l).map (.measure a 1 :: ·)

/-- The number of measurements. -/
def measurements : List (Op n) → ℕ
  | [] => 0
  | .gate _ :: l => measurements l
  | .measure _ _ :: l => measurements l + 1

theorem coins_length (l : List (Op n)) : (coins l).length = 2 ^ measurements l := by
  induction l with
  | nil => rfl
  | cons o l ih =>
    cases o with
    | gate G => simpa [coins, measurements] using ih
    | measure a c => simp [coins, measurements, ih, pow_succ, mul_two]

theorem machine_eq_count (l : List (Op n)) (T : Tableau n) (s : List (ZMod 2)) :
    machine (.ofOps l) T s =
      ((coins l).countP fun l' => (run l' T).2 = s : ℕ) / 2 ^ measurements l := by
  induction l generalizing T s with
  | nil => cases s <;> simp [Circuit.ofOps, machine, coins, run, measurements]
  | cons o l ih =>
    cases o with
    | gate G =>
      rw [Circuit.ofOps, machine, ih, coins, List.countP_map]; rfl
    | measure a c =>
      rw [Circuit.ofOps, coins, List.countP_append, List.countP_map, List.countP_map, measurements]
      cases s with
      | nil => simp [machine, run, Function.comp_def]
      | cons c s =>
        have hk : ∀ d : ZMod 2, (((coins l).countP
            ((fun l' => decide ((run l' T).2 = c :: s)) ∘ (Op.measure a d :: ·)) : ℕ) : ℝ) =
            (if (measureZ T a d).2 = c then machine (.ofOps l) (measureZ T a d).1 s else 0)
              * 2 ^ measurements l := by
          intro d
          by_cases hd : (measureZ T a d).2 = c
          · rw [if_pos hd, ih]
            simp [Function.comp_def, run, hd]
          · simp [Function.comp_def, run, hd]
        rw [machine, Nat.cast_add, hk, hk, pow_succ, show (univ : Finset (ZMod 2)) = {0, 1} from rfl,
          sum_pair (by decide)]
        field_simp

/-- **Counted**: for a fixed circuit with `m` measurements, the naive probability of a list of outcomes is the
number of coin strings on which `run` prints it, over `2^m`. -/
theorem born_eq_count (l : List (Op n)) (s : List (ZMod 2)) :
    born (.ofOps l) ket0 s =
      ((coins l).countP fun l' => (run l' init).2 = s : ℕ) / 2 ^ measurements l := by
  rw [born_eq_machine, machine_eq_count]

/-- The same for the packed machine on 32-bit words. -/
theorem born_eq_countW {m q : ℕ} (hq : n ≤ 32 * q) (h : 2 * n ≤ 32 * m) (l : List (Op n))
    (s : List (ZMod 2)) :
    born (.ofOps l) ket0 s =
      ((coins l).countP fun l' => (runW q h l' (encode h init)).2.map tb = s : ℕ) / 2 ^ measurements l := by
  rw [born_eq_count]
  simp only [← fun l' => congrArg Prod.snd (runW_init hq h l')]

/-! ## The same state -/

/-- The product of the destabilizers picked by `c`, up to sign. -/
def destab (T : Tableau n) (c : Fin n → ZMod 2) : Row n := ⟨∑ i, c i • (T (inl i)).p, 0⟩

theorem symp_destab {T : Tableau n} (hT : Valid T) (c : Fin n → ZMod 2) (i : Fin n) :
    symp (T (inr i)).p (destab T c).p = c i := by
  rw [symp_comm, destab, symp_sum_left]
  simp [symp_smul_left, hT.pair]

/-- A stabilizer multiplies the vector moved by `destab T c` by `(−1)^(c i)`. -/
theorem stab_destab {T : Tableau n} {ψ : State n} (hT : Valid T) (h : Tracks T ψ) (c : Fin n → ZMod 2)
    (i : Fin n) : (T (inr i)).mat *ᵥ ((destab T c).mat *ᵥ ψ) =
      (if c i = 0 then (1 : ℂ) else -1) • ((destab T c).mat *ᵥ ψ) := by
  have hs := symp_destab hT c i
  rcases (by decide : ∀ x : ZMod 2, x = 0 ∨ x = 1) (c i) with hc | hc <;> rw [hc] at hs ⊢
  · rw [Matrix.mulVec_mulVec, Row.mat_comm _ _ hs, ← Matrix.mulVec_mulVec, h i]; simp
  · rw [Matrix.mulVec_mulVec, Row.mat_anticomm _ _ hs, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, h i]; simp

/-- Vectors on which some stabilizer has different signs are orthogonal. -/
theorem orthogonal_of_sign {P : Row n} {u v : State n} {x y : ℂ} (hu : P.mat *ᵥ u = x • u)
    (hv : P.mat *ᵥ v = y • v) (hx : star x = x) (hxy : x ≠ y) : star u ⬝ᵥ v = 0 := by
  have h1 : star (P.mat *ᵥ u) ⬝ᵥ v = star u ⬝ᵥ (P.mat *ᵥ v) := by
    rw [Matrix.star_mulVec, Row.mat_hermitian, ← Matrix.dotProduct_mulVec]
  rw [hu, hv, star_smul, hx, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul] at h1
  have : (x - y) * (star u ⬝ᵥ v) = 0 := by linear_combination h1
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hxy)

/-- **A tableau determines its state**: two vectors it is right about are proportional. The `2^n` vectors
`destab T c · ψ` are orthogonal and of equal length, so they are a basis, and only `c = 0` has every sign
right. -/
theorem Tracks.unique {T : Tableau n} {ψ φ : State n} (hT : Valid T) (h : Tracks T ψ) (h0 : ψ ≠ 0)
    (hφ : Tracks T φ) : ∃ z : ℂ, φ = z • ψ := by
  set V : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ := Matrix.of fun b c => ((destab T c).mat *ᵥ ψ) b
  set N : ℂ := star ψ ⬝ᵥ ψ with hN
  have hN0 : N ≠ 0 := by
    rw [hN, ← len2_eq]; exact_mod_cast fun e => h0 (len2_eq_zero.1 e)
  have hsgn : ∀ x : ZMod 2, star (if x = 0 then (1 : ℂ) else -1) = if x = 0 then (1 : ℂ) else -1 := by
    intro x; split_ifs <;> simp
  have hne : ∀ x y : ZMod 2, x ≠ y → (if x = 0 then (1 : ℂ) else -1) ≠ if y = 0 then (1 : ℂ) else -1 := by
    intro x y hxy
    rcases (by decide : ∀ x y : ZMod 2, x ≠ y → (x = 0 ∧ y ≠ 0) ∨ (x ≠ 0 ∧ y = 0)) x y hxy with
      ⟨hx, hy⟩ | ⟨hx, hy⟩ <;> simp only [hx, hy, if_true, if_false] <;> norm_num
  have hVV : Vᴴ * V = N • 1 := by
    ext1 c d
    have he : (Vᴴ * V) c d = star ((destab T c).mat *ᵥ ψ) ⬝ᵥ ((destab T d).mat *ᵥ ψ) := rfl
    rw [he, Matrix.smul_apply]
    by_cases hcd : c = d
    · subst hcd
      rw [Matrix.star_mulVec, Row.mat_hermitian, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
        Row.mat_sq, Matrix.one_mulVec, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hcd
      rw [Matrix.one_apply_ne hcd, smul_zero]
      exact orthogonal_of_sign (stab_destab hT h c i) (stab_destab hT h d i) (hsgn _) (hne _ _ hi)
  have hVV' : V * (N⁻¹ • Vᴴ) = 1 := mul_eq_one_comm.1 (by
    rw [Matrix.smul_mul, hVV, smul_smul, inv_mul_cancel₀ hN0, one_smul])
  have hd0 : destab T 0 = 1 := by
    simp only [destab, Pi.zero_apply, zero_smul, sum_const_zero]; rfl
  have hVφ : Vᴴ *ᵥ φ = Pi.single 0 (star ψ ⬝ᵥ φ) := by
    funext c
    have he : (Vᴴ *ᵥ φ) c = star ((destab T c).mat *ᵥ ψ) ⬝ᵥ φ := rfl
    rw [he]
    by_cases hc : c = 0
    · subst hc; rw [hd0, Row.mat_one, Matrix.one_mulVec, Pi.single_eq_same]
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 hc
      rw [Pi.single_eq_of_ne hc]
      refine orthogonal_of_sign (y := 1) (stab_destab hT h c i) ?_ (hsgn _) ?_
      · rw [one_smul]; exact hφ i
      · simpa using hne _ _ hi
  refine ⟨N⁻¹ * (star ψ ⬝ᵥ φ), ?_⟩
  have hV0 : V.col 0 = ψ := by
    funext b
    change ((destab T 0).mat *ᵥ ψ) b = ψ b
    rw [hd0, Row.mat_one, Matrix.one_mulVec]
  calc φ = (V * (N⁻¹ • Vᴴ)) *ᵥ φ := by rw [hVV', Matrix.one_mulVec]
    _ = N⁻¹ • (V *ᵥ Pi.single 0 (star ψ ⬝ᵥ φ)) := by
      rw [Matrix.mul_smul, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hVφ]
    _ = _ := by
      rw [Matrix.mulVec_single, hV0, mul_smul]
      congr 1
      funext b; simp [mul_comm]

/-- The naive simulator's vector after a fixed circuit that printed the outcomes `s`. -/
noncomputable def collapsed : List (Op n) → State n → List (ZMod 2) → State n
  | [], ψ, _ => ψ
  | .gate G :: l, ψ, s => collapsed l (G.matC *ᵥ ψ) s
  | .measure _ _ :: _, ψ, [] => ψ
  | .measure a _ :: l, ψ, c :: s => collapsed l (collapse a c ψ) s

theorem Tracks.run {T : Tableau n} {ψ : State n} (hT : Valid T) (h : Tracks T ψ) (h0 : ψ ≠ 0)
    (l : List (Op n)) :
    Tracks (run l T).1 (collapsed l ψ (run l T).2) ∧ collapsed l ψ (run l T).2 ≠ 0 := by
  induction l generalizing T ψ with
  | nil => exact ⟨h, h0⟩
  | cons o l ih =>
    cases o with
    | gate G => exact ih (hT.act G) (h.act G) (gate_ne_zero G h0)
    | measure a c => exact ih (hT.measureZ a c) (h.measureZ hT h0 a c).1 (h.measureZ hT h0 a c).2

/-- **The same state**: after any run from `|0…0⟩`, the vectors the final tableau is right about are exactly the
multiples of the naive simulator's vector for the same outcomes, which is not zero. -/
theorem run_state (l : List (Op n)) :
    collapsed l ket0 (run l init).2 ≠ 0 ∧
      ∀ φ, Tracks (run l init).1 φ ↔ ∃ z : ℂ, φ = z • collapsed l ket0 (run l init).2 := by
  obtain ⟨h, h0⟩ := tracks_init.run valid_init ket0_ne_zero l
  refine ⟨h0, fun φ => ⟨fun hφ => h.unique (valid_run l) h0 hφ, ?_⟩⟩
  rintro ⟨z, rfl⟩ i
  exact (h i).smul z

end CliffordMachine
