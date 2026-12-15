import CliffordMachine.Matrices

/-!
# What the tableau says about the state

A row *fixes* a state when its matrix leaves the state unchanged, and a tableau *tracks* a state when every
stabilizer fixes it. `|0…0⟩` is tracked by the initial tableau (`tracks_init`), and tracking survives gates
(`Tracks.act`). So the outcomes of `measureZ` are statements about the state:

* deterministic: the state is already an eigenstate of `Z_a`, with the outcome the scratch row gives
  (`Tracks.deterministic`);
* random: the new tableau tracks the projected state for either bit (`Tracks.random`), and the two
  projections have the same length (`random_equal`), so the random bit is a fair coin.

The projected state is kept as `ψ + (−1)^c Z_a ψ`, which is twice the projection.
-/

namespace CliffordMachine

open Finset Matrix Sum

variable {n : ℕ}

/-- A state: one amplitude per bit string. No normalization is asked. -/
abbrev State (n : ℕ) := (Fin n → ZMod 2) → ℂ

/-- The matrix of a row. -/
noncomputable def Row.mat (P : Row n) : Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ := decodeC P.toPauli

/-- The row leaves the state unchanged. -/
def Row.Fixes (P : Row n) (ψ : State n) : Prop := P.mat *ᵥ ψ = ψ

/-- Every stabilizer of the tableau fixes the state. -/
def Tracks (T : Tableau n) (ψ : State n) : Prop := ∀ i, (T (inr i)).Fixes ψ

theorem Row.mat_mul (P Q : Row n) (h : symp P.p Q.p = 0) : (P.mul Q).mat = P.mat * Q.mat := by
  rw [Row.mat, Row.toPauli_mul P Q h, decodeC_mul]; rfl

theorem Row.mat_one : (1 : Row n).mat = 1 := by rw [Row.mat, Row.toPauli_one, decodeC_one]

theorem Row.Fixes.mul {P Q : Row n} {ψ : State n} (hP : P.Fixes ψ) (hQ : Q.Fixes ψ)
    (h : symp P.p Q.p = 0) : (P.mul Q).Fixes ψ := by
  rw [Row.Fixes, Row.mat_mul P Q h, ← Matrix.mulVec_mulVec, hQ, hP]

theorem Row.mat_comm (P Q : Row n) (h : symp P.p Q.p = 0) : P.mat * Q.mat = Q.mat * P.mat := by
  have hc := (Pauli.commute_iff P.toPauli Q.toPauli).2 h
  rw [Row.mat, Row.mat, ← decodeC_mul, hc, decodeC_mul]

/-- Flipping the sign bit negates the matrix. -/
theorem Row.mat_neg (p : Bits n) (r : ZMod 2) : (⟨p, r + 1⟩ : Row n).mat = -(⟨p, r⟩ : Row n).mat := by
  ext1 c b
  simp only [Row.mat, decodeC, decode, Row.toPauli, Matrix.map_apply, Matrix.smul_apply, Matrix.neg_apply,
    smul_eq_mul]
  rw [(by decide : ∀ r, iu (dbl (r + 1)) = -iu (dbl r)) r, neg_mul, map_neg]

theorem Row.mat_anticomm (P Q : Row n) (h : symp P.p Q.p = 1) : P.mat * Q.mat = -(Q.mat * P.mat) := by
  have hk := Pauli.anticommute P.toPauli Q.toPauli h
  have h2 : decodeC (⟨2, 0⟩ : Pauli n) = -1 := by
    have := Row.mat_neg (n := n) 0 0
    rw [show (⟨0, 0⟩ : Row n) = 1 from rfl, Row.mat_one] at this
    exact this
  rw [Row.mat, Row.mat, ← decodeC_mul, hk, decodeC_mul, h2, decodeC_mul, neg_mul, one_mul]

/-! ## The initial state and gates -/

/-- The state `|0…0⟩`. -/
def ket0 : State n := Pi.single 0 1

theorem tracks_init : Tracks (init (n := n)) ket0 := fun i => by
  funext c
  rw [ket0, Matrix.mulVec_single_one]
  simp only [Matrix.col_apply, Row.mat, decodeC, decode, Matrix.map_apply, tensor_apply,
    init, zRow, Row.toPauli, map_zero, iu_zero, one_smul]
  by_cases hc : c = 0
  · subst hc
    rw [Pi.single_eq_same, prod_eq_one, map_one]
    intro j _
    by_cases hj : j = i
    · subst hj; rw [Pi.single_eq_same]; exact (by decide : σ (0, 1) 0 0 = 1)
    · rw [Pi.single_eq_of_ne hj]; exact (by decide : σ 0 0 0 = 1)
  · rw [Pi.single_eq_of_ne hc]
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hc
    rw [prod_eq_zero (mem_univ j), map_zero]
    by_cases hi : j = i
    · subst hi; rw [Pi.single_eq_same]
      exact (by decide : ∀ c : ZMod 2, c ≠ 0 → σ (0, 1) c 0 = 0) _ hj
    · rw [Pi.single_eq_of_ne hi]
      exact (by decide : ∀ c : ZMod 2, c ≠ 0 → σ 0 c 0 = 0) _ hj

/-- A gate moves the state by its unitary and the tableau by its row rule, and tracking is kept. -/
theorem Tracks.act {T : Tableau n} {ψ : State n} (h : Tracks T ψ) (G : Gate n) :
    Tracks (T.act G) (G.matC *ᵥ ψ) := fun i => by
  have hu : G.matCᴴ * G.matC = 1 := mul_eq_one_comm.1 (matC_unitary G)
  change ((T (inr i)).act G).mat *ᵥ _ = _
  rw [Row.mat, Row.toPauli_act, decodeC_act, Matrix.mulVec_mulVec, Matrix.mul_assoc, hu, Matrix.mul_one,
    ← Matrix.mulVec_mulVec]
  exact congrArg _ (h i)

/-! ## Measurement -/

theorem fixes_foldr {ψ : State n} (l : List (Row n)) (hc : Reduction.Commuting l) (h : ∀ P ∈ l, P.Fixes ψ) :
    (l.foldr Row.mul 1).Fixes ψ := by
  induction l with
  | nil => rw [List.foldr_nil, Row.Fixes, Row.mat_one, Matrix.one_mulVec]
  | cons P l ih =>
    refine (h P (by simp)).mul (ih (fun Q hQ R hR => hc Q (by simp [hQ]) R (by simp [hR]))
      fun Q hQ => h Q (by simp [hQ])) ?_
    rw [foldr_bits, symp_comm]
    exact symp_list_sum l _ fun Q hQ => hc Q (by simp [hQ]) P (by simp)

/-- **Deterministic case**: the state is fixed by `(−1)^r Z_a` with `r` the outcome, that is
`Z_a ψ = (−1)^r ψ`. -/
theorem Tracks.deterministic {T : Tableau n} {ψ : State n} (hT : Valid T) (h : Tracks T ψ) (a : Fin n)
    (hd : ∀ p, (T (inr p)).x a = 0) : (zRow a (scratch T a).r).Fixes ψ := by
  rw [← scratch_eq hT a hd]
  refine fixes_foldr _ (hT.selected_commuting a) fun P hP => ?_
  simp only [selected, List.mem_map] at hP
  obtain ⟨i, _, rfl⟩ := hP
  exact h i

/-- Twice the projection of the state onto outcome `c`. -/
noncomputable def project (a : Fin n) (c : ZMod 2) (ψ : State n) : State n := ψ + (zRow a c).mat *ᵥ ψ

theorem Row.mat_sq (P : Row n) : P.mat * P.mat = 1 := by
  rw [← Row.mat_mul P P (symp_self _)]
  have : P.mul P = 1 := by
    apply Row.toPauli_injective
    rw [Row.toPauli_mul P P (symp_self _), Row.toPauli_one]
    ext1
    · simp only [Pauli.mul_k, Row.toPauli, gSum, g_self, sum_const_zero, add_zero, Pauli.one_k]
      exact (by decide : ∀ r, dbl r + dbl r = 0) _
    · exact Pauli.bits_add_self _
  rw [this, Row.mat_one]

/-- A row that commutes with `Z_a` and fixes the state fixes its projection. -/
theorem Row.Fixes.project {P : Row n} {ψ : State n} (h : P.Fixes ψ) (a : Fin n) (c : ZMod 2)
    (hx : P.x a = 0) : P.Fixes (project a c ψ) := by
  have hs : symp P.p (zRow a c).p = 0 := by rw [symp_comm, symp_zRow]; exact hx
  rw [Row.Fixes, CliffordMachine.project, Matrix.mulVec_add, Matrix.mulVec_mulVec, Row.mat_comm _ _ hs,
    ← Matrix.mulVec_mulVec, h]

/-- **Random case**: for either bit the new tableau tracks the state projected onto that outcome. -/
theorem Tracks.random {T : Tableau n} {ψ : State n} (hT : Valid T) (h : Tracks T ψ) (a p : Fin n)
    (hp : (T (inr p)).x a = 1) (c : ZMod 2) : Tracks (measureRandom T a p c) (project a c ψ) := fun i => by
  by_cases hi : i = p
  · have : measureRandom T a p c (inr i) = zRow a c := by simp [measureRandom, hi]
    rw [this, Row.Fixes, project, Matrix.mulVec_add, Matrix.mulVec_mulVec, Row.mat_sq, Matrix.one_mulVec,
      add_comm]
  · refine Row.Fixes.project ?_ a c ((measureRandom_x hp c).1 i)
    have : measureRandom T a p c (inr i) = step1 T a p (inr i) := by simp [measureRandom, hi]
    rw [this, step1]
    split_ifs
    · exact (h p).mul (h i) (hT.stab p i)
    · exact h i

/-- The pivot carries one projection to the other. -/
theorem pivot_project {P : Row n} {ψ : State n} (h : P.Fixes ψ) (a : Fin n) (c : ZMod 2) (hx : P.x a = 1) :
    P.mat *ᵥ project a c ψ = project a (c + 1) ψ := by
  have hs : symp P.p (zRow a c).p = 1 := by rw [symp_comm, symp_zRow]; exact hx
  have hn : (zRow a (c + 1)).mat = -(zRow a c).mat := Row.mat_neg _ _
  rw [project, project, Matrix.mulVec_add, Matrix.mulVec_mulVec, Row.mat_anticomm _ _ hs, hn,
    Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, h, Matrix.neg_mulVec]

theorem Row.mat_hermitian (P : Row n) : P.matᴴ = P.mat := by
  rw [Row.mat, decodeC, ← map_cx_conjTranspose]
  congr 1
  ext1 c b
  simp only [decode, Row.toPauli, Matrix.conjTranspose_apply, Matrix.smul_apply, tensor_apply, smul_eq_mul,
    star_mul', star_prod]
  rw [(by decide : ∀ r, star (iu (dbl r)) = iu (dbl r)) P.r]
  congr 1
  exact prod_congr rfl fun j _ =>
    congrFun (congrFun ((by decide : ∀ u, (σ u)ᴴ = σ u) (P.p j)) (c j)) (b j)

/-- **The coin is fair**: in the random case the two projections have the same squared length. -/
theorem random_equal {T : Tableau n} {ψ : State n} (h : Tracks T ψ) (a p : Fin n)
    (hp : (T (inr p)).x a = 1) (c : ZMod 2) :
    star (project a (c + 1) ψ) ⬝ᵥ project a (c + 1) ψ = star (project a c ψ) ⬝ᵥ project a c ψ := by
  rw [← pivot_project (h p) a c hp, Matrix.star_mulVec, Row.mat_hermitian, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, Row.mat_sq, Matrix.one_mulVec]

end CliffordMachine
