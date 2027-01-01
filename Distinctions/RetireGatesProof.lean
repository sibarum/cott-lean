import Distinctions.RetireProof
import Distinctions.RetireGates

/-!
# The program for complex gates is right

`RetireGates.lean` has the program. Wire `0` is the signal, and the other wires are records that start blank. From some step on, the record `A` is to be a fresh one. This file proves, for every circuit whose steps are `H`, `X`, `Y`, `Z`, `S`, `T`, their inverses, real turns and `CX` between any two wires:

* `RETIRE` exactly when no test can tell the two circuits apart, also with a reference (`retire_right`);
* `KEEP` exactly when a test of the signal alone can (`keep_right`);
* it answers exactly for the circuits with good wires and turns (`answers_iff`);
* the gaps in its explanation are the changes of the chance (`gap_right`).

**A reference adds nothing here** (`jointly_alone`). For real tests it does (`ReuseRule.jointly_iff`): the signal alone does not see the opposite kind, and a complex test does.

**How**: as in `RetireProof.lean`. A term reads one number from two states (`red`), and a step of the circuit changes it as the program changes the term (`red_one`, `red_cx`). `den_differ` is the one step where the two circuits part. That the numbers of the program are zero only
when they are zero uses that the square root of two is not a fraction (`val_eq_zero`).

Not proved: the reading of the text into gates, which also writes `CZ` and `SWAP` with the other gates (`tools/record-reuse/Checker.lean`), and how long the program runs.
-/

namespace Distinctions.RetireGates

open Matrix Finset Function Distinctions.Retire Complex

/-! ## Numbers -/

noncomputable def r2 : ℂ := ((√2 : ℝ) : ℂ)
theorem r2_sq : r2 * r2 = 2 := by
  rw [r2, ← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
theorem r2_conj : (starRingEnd ℂ) r2 = r2 := conj_ofReal _

/-- The number that `a + bω + cω² + dω³` stands for. -/
noncomputable def W.val (w : W) : ℂ := w.a + w.c * I + (w.b - w.d) * (r2 / 2) + (w.b + w.d) * (r2 / 2) * I

theorem val_add (u v : W) : (u.add v).val = u.val + v.val := by simp only [W.val, W.add]; push_cast; ring
theorem val_neg (u : W) : u.neg.val = -u.val := by simp only [W.val, W.neg]; push_cast; ring
theorem val_mul (u v : W) : (u.mul v).val = u.val * v.val := by
  have h := r2_sq
  have i := I_mul_I
  simp only [W.val, W.mul]; push_cast
  linear_combination (-(u.b - u.d : ℂ) * (v.b - v.d) / 4 - ((u.b - u.d : ℂ) * (v.b + v.d) + (u.b + u.d) * (v.b - v.d)) / 4 * I - (u.b + u.d : ℂ) * (v.b + v.d) / 4 * (I * I)) * h +
    (-(u.c : ℂ) * v.c - ((u.c : ℂ) * (v.b + v.d) + (u.b + u.d) * v.c) * (r2 / 2) - (u.b + u.d : ℂ) * (v.b + v.d) / 2) * i
theorem val_zero : W.zero.val = 0 := by simp [W.val, W.zero]
theorem val_one : W.one.val = 1 := by simp [W.val, W.one]
theorem val_i : W.i.val = I := by simp [W.val, W.i]
theorem val_root : W.root.val = r2 := by simp [W.val, W.root]; ring
theorem val_int (n : ℤ) : (W.int n).val = n := by simp [W.val, W.int]

/-- **The test for zero is exact.** -/
theorem val_eq_zero {w : W} : w.val = 0 ↔ w = W.zero := by
  constructor
  · intro h
    have key : ∀ a b : ℤ, (a : ℝ) + b * (√2 / 2) = 0 → a = 0 ∧ b = 0 := fun a b h => by
      have hb : b = 0 := by
        by_contra hb
        refine irrational_sqrt_two ⟨-(2 * a) / b, ?_⟩
        have : (b : ℝ) ≠ 0 := Int.cast_ne_zero.2 hb
        push_cast; field_simp; linarith
      subst hb; simp at h; exact ⟨h, rfl⟩
    have re := congrArg Complex.re h
    have im := congrArg Complex.im h
    simp [W.val, r2] at re im
    obtain ⟨a, x⟩ := key w.a (w.b - w.d) (by push_cast; linarith)
    obtain ⟨c, y⟩ := key w.c (w.b + w.d) (by push_cast; linarith)
    cases w; simp only [W.zero, W.mk.injEq] at *; omega
  · rintro rfl; exact val_zero

/-! ## Gates on one wire -/

def sgn (b : Bool) (s : Fin 2) : ℂ := if b ∧ s = 1 then -1 else 1

/-- The matrix of a gate, with its size divided out. -/
noncomputable def Local.mat : Local → Matrix (Fin 2) (Fin 2) ℂ
  | .h => !![r2 / 2, r2 / 2; r2 / 2, -(r2 / 2)]
  | .x => !![0, 1; 1, 0]
  | .y => !![0, -I; I, 0]
  | .z => !![1, 0; 0, -1]
  | .s => !![1, 0; 0, I]
  | .sdg => !![1, 0; 0, -I]
  | .t => !![1, 0; 0, r2 / 2 * (1 + I)]
  | .tdg => !![1, 0; 0, r2 / 2 * (1 - I)]
  | .turn p q => !![((p / √(p ^ 2 + q ^ 2) : ℝ) : ℂ), ((q / √(p ^ 2 + q ^ 2) : ℝ) : ℂ); -((q / √(p ^ 2 + q ^ 2) : ℝ) : ℂ), ((p / √(p ^ 2 + q ^ 2) : ℝ) : ℂ)]

theorem turn_size {p q : ℤ} (h : p ≠ 0 ∨ q ≠ 0) : (0 : ℝ) < (p : ℝ) ^ 2 + (q : ℝ) ^ 2 := by
  rcases h with h | h <;> have : ((_ : ℤ) : ℝ) ≠ 0 := Int.cast_ne_zero.2 h <;> positivity

theorem row_ok (l : Local) (fine : l.fine = true) (a e : Bool) (i j : Fin 2) :
    l.scale.val * ∑ v, sgn e v * ((starRingEnd ℂ) (l.mat v i) * l.mat (fl a v) j) =
      ((row l a e).map fun r => r.2.2.val * if fl r.1 i = j then sgn r.2.1 i else 0).sum := by
  have two : (1 : Fin 2) + 1 = 0 := rfl
  have h := r2_sq
  have ii := I_mul_I
  cases l with
  | turn p q =>
    have pos := turn_size (p := p) (q := q) (by simpa [Local.fine] using fine)
    have sq : √((p : ℝ) ^ 2 + (q : ℝ) ^ 2) * √((p : ℝ) ^ 2 + (q : ℝ) ^ 2) = (p : ℝ) ^ 2 + (q : ℝ) ^ 2 := Real.mul_self_sqrt pos.le
    have k : ((p : ℝ) * p + q * q) * ((√((p : ℝ) ^ 2 + (q : ℝ) ^ 2))⁻¹ * (√((p : ℝ) ^ 2 + (q : ℝ) ^ 2))⁻¹) = 1 := by
      rw [← mul_inv, sq, ← _root_.pow_two, ← _root_.pow_two]; exact mul_inv_cancel₀ pos.ne'
    have k' : ((p : ℂ) * p + q * q) * ((((√((p : ℝ) ^ 2 + (q : ℝ) ^ 2))⁻¹ : ℝ) : ℂ) * (((√((p : ℝ) ^ 2 + (q : ℝ) ^ 2))⁻¹ : ℝ) : ℂ)) = 1 := by exact_mod_cast k
    have c := conj_ofReal (√((p : ℝ) ^ 2 + (q : ℝ) ^ 2))⁻¹
    simp only [Local.mat, div_eq_mul_inv, ofReal_mul]
    generalize (((√((p : ℝ) ^ 2 + (q : ℝ) ^ 2))⁻¹ : ℝ) : ℂ) = m at k' c ⊢
    refine Eq.trans ?_ ((congrArg (· * _) k').trans (one_mul _))
    cases a <;> cases e <;> fin_cases i <;> fin_cases j <;>
      simp [Local.scale, row, fl, sgn, two, Fin.sum_univ_two, val_int, c] <;> first | ring1 | (ring_nf; simp)
  | _ =>
    cases a <;> cases e <;> fin_cases i <;> fin_cases j <;>
      simp [Local.mat, Local.scale, row, fl, sgn, two, Fin.sum_univ_two, val_one, val_neg, val_i, val_root, r2_conj] <;>
      ring_nf
    all_goals
      have c2 : (starRingEnd ℂ) 2 = 2 := map_ofNat _ 2
      have h2 : r2 ^ 2 = 2 := by rw [_root_.pow_two, h]
      have h3 : r2 ^ 3 = 2 * r2 := by rw [pow_succ, h2]
      simp only [c2, h2, h3, I_sq]; ring

/-! ## States -/

section
variable {R : Type} [Fintype R] [DecidableEq R]

/-- A number for each value of all wires. -/
abbrev State (R : Type) := (R → Fin 2) → ℂ

/-- What two states read of one term. -/
noncomputable def red (x z : R → Bool) (f h : State R) : ℂ := ∑ r : R → Fin 2, (∏ j, sgn (z j) (r j)) * ((starRingEnd ℂ) (f r) * h fun j => fl (x j) (r j))

noncomputable def actOne (k : R) (U : Matrix (Fin 2) (Fin 2) ℂ) (f : State R) : State R := fun r => ∑ v, U (r k) v * f (update r k v)
/-- The wire `t` is flipped when the wire `c` is `1`. -/
def actCx (c t : R) (f : State R) : State R := fun r => f (update r t (r t + r c))

theorem sum_twice' (i : R) (F : (R → Fin 2) → ℂ) : ∑ r, ∑ v, F (update r i v) = 2 * ∑ r, F r := by
  have : ∑ r, ∑ v, F (update r i v) = ∑ r : R → Fin 2, ∑ _v : Fin 2, F r := by
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    exact Fintype.sum_bijective (fun a : (R → Fin 2) × Fin 2 => (update a.1 i a.2, a.1 i)) (Involutive.bijective fun a => by simp) _ _ fun _ => rfl
  rw [this, mul_sum]; simp

theorem red_split (k : R) (x z : R → Bool) (f h : State R) : 2 * red x z f h = ∑ r : R → Fin 2, (∏ j ∈ univ.erase k, sgn (z j) (r j)) *
    ∑ v, sgn (z k) v * ((starRingEnd ℂ) (f (update r k v)) * h (update (fun j => fl (x j) (r j)) k (fl (x k) v))) := by
  rw [red, ← sum_twice' k]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun v _ => ?_
  have e1 : ∏ j ∈ univ.erase k, sgn (z j) (update r k v j) = ∏ j ∈ univ.erase k, sgn (z j) (r j) :=
    prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)]
  have e2 : (fun j => fl (x j) (update r k v j)) = update (fun j => fl (x j) (r j)) k (fl (x k) v) := by
    funext j
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj]
  rw [← mul_prod_erase univ _ (mem_univ k), update_self, e1, e2]; ring

theorem red_split' (k : R) (x z : R → Bool) (a e : Bool) (f h : State R) : 2 * red (update x k a) (update z k e) f h = ∑ r : R → Fin 2, (∏ j ∈ univ.erase k, sgn (z j) (r j)) *
    ∑ v, sgn e v * ((starRingEnd ℂ) (f (update r k v)) * h (update (fun j => fl (x j) (r j)) k (fl a v))) := by
  rw [red_split k]
  refine sum_congr rfl fun r _ => ?_
  have e1 : ∏ j ∈ univ.erase k, sgn (update z k e j) (r j) = ∏ j ∈ univ.erase k, sgn (z j) (r j) :=
    prod_congr rfl fun j hj => by rw [update_of_ne (ne_of_mem_erase hj)]
  have e2 : ∀ w, update (fun j => fl (update x k a j) (r j)) k w = update (fun j => fl (x j) (r j)) k w := fun w => by
    funext j
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj]
  simp only [e1, e2, update_self]

/-- **A gate on one wire**, if the list `L` says what becomes of the kind `(x k, z k)`. -/
theorem red_one (k : R) (U : Matrix (Fin 2) (Fin 2) ℂ) (m : ℂ) (L : List (Bool × Bool × W)) (x z : R → Bool)
    (ok : ∀ i j, m * ∑ v, sgn (z k) v * ((starRingEnd ℂ) (U v i) * U (fl (x k) v) j) = (L.map fun r => r.2.2.val * if fl r.1 i = j then sgn r.2.1 i else 0).sum)
    (f h : State R) : m * red x z (actOne k U f) (actOne k U h) = (L.map fun r => r.2.2.val * red (update x k r.1) (update z k r.2.1) f h).sum := by
  refine mul_left_cancel₀ (two_ne_zero (α := ℂ)) ?_
  have inner : ∀ u w : Fin 2 → ℂ, m * ∑ v, sgn (z k) v * ((starRingEnd ℂ) (∑ i, U v i * u i) * ∑ j, U (fl (x k) v) j * w j) =
      (L.map fun r => r.2.2.val * ∑ v, sgn r.2.1 v * ((starRingEnd ℂ) (u v) * w (fl r.1 v))).sum := fun u w => by
    have a : m * ∑ v, sgn (z k) v * ((starRingEnd ℂ) (∑ i, U v i * u i) * ∑ j, U (fl (x k) v) j * w j) =
        ∑ i, ∑ j, (starRingEnd ℂ) (u i) * w j * (m * ∑ v, sgn (z k) v * ((starRingEnd ℂ) (U v i) * U (fl (x k) v) j)) := by
      simp only [Fin.sum_univ_two, map_add, map_mul]; ring
    rw [a]; simp only [ok]
    clear a ok
    induction L with
    | nil => simp
    | cons r L ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, sum_add_distrib, ih]
      congr 1
      obtain ⟨b, e, c⟩ := r
      have two : (1 : Fin 2) + 1 = 0 := rfl
      cases b <;> simp [Fin.sum_univ_two, fl, two] <;> ring
  have lhs : 2 * (m * red x z (actOne k U f) (actOne k U h)) = ∑ r : R → Fin 2, (∏ j ∈ univ.erase k, sgn (z j) (r j)) *
      (L.map fun q => q.2.2.val * ∑ v, sgn q.2.1 v * ((starRingEnd ℂ) (f (update r k v)) * h (update (fun j => fl (x j) (r j)) k (fl q.1 v)))).sum := by
    rw [mul_left_comm, red_split k, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    have := inner (fun v => f (update r k v)) (fun v => h (update (fun j => fl (x j) (r j)) k v))
    rw [← this]
    simp only [actOne, update_self, update_idem]; ring
  rw [lhs]
  clear lhs inner ok
  induction L with
  | nil => simp
  | cons q L ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, sum_add_distrib, ih]
    congr 1
    rw [mul_left_comm, red_split', mul_sum]
    exact sum_congr rfl fun r _ => by ring

theorem red_cx {c t : R} (ne : c ≠ t) (x z : R → Bool) (f h : State R) :
    red x z (actCx c t f) (actCx c t h) = red (update x t (x t ^^ x c)) (update z c (z c ^^ z t)) f h := by
  have two : ∀ s t : Fin 2, s + t + t = s := by decide
  refine Fintype.sum_bijective (fun r : R → Fin 2 => update r t (r t + r c)) (Involutive.bijective fun r => by simp [two, ne]) _ _ fun r => ?_
  have hc : update r t (r t + r c) c = r c := update_of_ne ne _ _
  have key : ∀ (a b : Bool) (s w : Fin 2), fl b s + fl a w = fl (b ^^ a) (s + w) := by decide
  have p : ∏ j, sgn (update z c (z c ^^ z t) j) (update r t (r t + r c) j) = ∏ j, sgn (z j) (r j) := by
    have mc : c ∈ univ.erase t := mem_erase.2 ⟨ne, mem_univ c⟩
    rw [← mul_prod_erase univ _ (mem_univ t), ← mul_prod_erase (univ.erase t) _ mc, ← mul_prod_erase univ (fun j => sgn (z j) (r j)) (mem_univ t),
      ← mul_prod_erase (univ.erase t) (fun j => sgn (z j) (r j)) mc, ← mul_assoc, ← mul_assoc]
    congr 1
    · rw [update_self, update_self, hc, update_of_ne ne.symm]
      generalize z t = b; generalize z c = b'; generalize r t = s; generalize r c = w
      cases b <;> cases b' <;> fin_cases s <;> fin_cases w <;> simp [sgn]
    · exact prod_congr rfl fun j hj => by
        have h1 := ne_of_mem_erase hj
        have h2 := ne_of_mem_erase (mem_of_mem_erase hj)
        rw [update_of_ne h1, update_of_ne h2]
  rw [p]
  simp only [actCx]
  congr 3
  funext j
  by_cases hj : j = t
  · subst hj; simp only [update_self, key]
  · simp [hj]

/-- The wires `i` and `j` change places. -/
def swp (i j : R) (f : State R) : State R := fun r => f (r ∘ Equiv.swap i j)

theorem red_swp (i j : R) (x z : R → Bool) (f h : State R) : red x z (swp i j f) (swp i j h) = red (x ∘ Equiv.swap i j) (z ∘ Equiv.swap i j) f h := by
  refine Fintype.sum_bijective (fun r : R → Fin 2 => r ∘ Equiv.swap i j) (Involutive.bijective fun r => by funext k; simp) _ _ fun r => ?_
  congr 1
  exact (Equiv.prod_comp (Equiv.swap i j) fun k => sgn (z k) (r k)).symm

/-- The wire `i` is still at `0`. -/
def Blank (i : R) (f : State R) : Prop := ∀ r, r i ≠ 0 → f r = 0

theorem red_blank {i : R} {f h : State R} (hf : Blank i f) (hh : Blank i h) (x z : R → Bool) :
    (x i = true → red x z f h = 0) ∧ ∀ b, red x (update z i b) f h = red x z f h := by
  constructor
  · intro hx
    refine sum_eq_zero fun r _ => ?_
    by_cases hr : r i = 0
    · rw [hh _ (by simp [hx, fl, hr])]; ring
    · rw [hf _ hr]; simp
  · intro b
    refine sum_congr rfl fun r _ => ?_
    by_cases hr : r i = 0
    · congr 1
      refine prod_congr rfl fun j _ => ?_
      by_cases hj : j = i
      · subst hj; simp [hr, sgn]
      · rw [update_of_ne hj]
    · rw [hf _ hr]; simp
end

/-! ## Tables -/

section
variable {M : ℕ}

theorem bits_put (X : ℕ) (k : Fin M) (b : Bool) : bits M (put X k b) = update (bits M X) k b := by
  unfold put
  split_ifs with h
  · rw [← h]; exact (update_eq_self k (bits M X)).symm
  · rw [bits_flip]; congr 1
    simp only [bits]; revert h; cases X.testBit (k : ℕ) <;> cases b <;> simp

theorem put_bit (X k i : ℕ) (b : Bool) : (put X k b).testBit i = if i = k then b else X.testBit i := by
  unfold put
  by_cases h : X.testBit k = b
  · rw [if_pos h]; split_ifs with e
    · rw [e, h]
    · rfl
  · rw [if_neg h, Nat.testBit_xor, Nat.testBit_two_pow]
    split_ifs with e
    · subst e; revert h; cases X.testBit i <;> cases b <;> simp
    · simp [Ne.symm e]

noncomputable def tv (f h : State (Fin M)) (t : Term) : ℂ := t.c.val * red (bits M t.x) (bits M t.z) f h
noncomputable def den (T : Table) (f h : State (Fin M)) : ℂ := (T.map (tv f h)).sum

theorem den_cons (t : Term) (T : Table) (f h : State (Fin M)) : den (t :: T) f h = tv f h t + den T f h := by simp [den]

theorem den_push (t : Term) (T : Table) (f h : State (Fin M)) : den (push t T) f h = tv f h t + den T f h := by
  unfold push; split_ifs with c
  · simp [tv, c, val_zero]
  · exact den_cons ..

theorem den_squash (T : Table) : ∀ (t : Term) (out : Table) (f h : State (Fin M)), den (squash t T out) f h = tv f h t + den T f h + den out f h := by
  induction T with
  | nil => intro t out f h; rw [squash, den_push]; simp [den]
  | cons u T ih =>
    intro t out f h
    rw [squash, den_cons]
    split_ifs with s
    · rw [ih]; simp only [tv, s.1, s.2, val_add]; ring
    · rw [ih, den_push]; ring

theorem den_tidy (T : Table) (f h : State (Fin M)) : den (tidy T) f h = den T f h := by
  have p : den (T.mergeSort Term.before) f h = den T f h := ((List.mergeSort_perm T _).map _).sum_eq
  rw [← p, tidy]
  cases T.mergeSort Term.before with
  | nil => rfl
  | cons t T => simp only [den_squash, den_cons]; simp [den]

theorem den_flatMap (T : Table) (F : Term → Table) (f h : State (Fin M)) : den (T.flatMap F) f h = (T.map fun t => den (F t) f h).sum := by
  induction T with
  | nil => rfl
  | cons t T ih => rw [List.flatMap_cons, List.map_cons, List.sum_cons, ← ih]; simp [den]

theorem den_mul (m : ℂ) (T : Table) (f h : State (Fin M)) : m * den T f h = (T.map fun t => m * tv f h t).sum := by
  rw [den, List.sum_map_mul_left]

/-- What a gate does with a state. There are `N` wires and a fresh one. -/
noncomputable def act (N : ℕ) : Gate → State (Fin (N + 1)) → State (Fin (N + 1))
  | .one k l => actOne (Fin.ofNat (N + 1) k) l.mat
  | .cx c t => actCx (Fin.ofNat (N + 1) c) (Fin.ofNat (N + 1) t)

noncomputable def run (N : ℕ) : List Gate → State (Fin (N + 1)) → State (Fin (N + 1))
  | [], f => f
  | g :: L, f => run N L (act N g f)

def Gate.scale : Gate → W
  | .one _ l => l.scale
  | .cx _ _ => W.one

theorem wire_lt {N : ℕ} {g : Gate} (ok : g.fine N = true) {k : ℕ} (h : k ∈ g.wires) : k < N := by
  cases g <;> simp_all [Gate.fine, Gate.wires]
  omega

theorem den_pull {N : ℕ} {g : Gate} (ok : g.fine N = true) (T : Table) (f h : State (Fin (N + 1))) :
    den (pull g T) f h = g.scale.val * den T (act N g f) (act N g h) := by
  cases g with
  | one k l =>
    simp only [Gate.fine, Bool.and_eq_true, decide_eq_true_eq] at ok
    have hk : ((Fin.ofNat (N + 1) k : Fin (N + 1)) : ℕ) = k := Nat.mod_eq_of_lt (by omega)
    rw [pull, den_tidy, den_flatMap, den_mul]
    congr 1; refine List.map_congr_left fun t _ => ?_
    have bx : ∀ b, bits (N + 1) (put t.x k b) = update (bits (N + 1) t.x) (Fin.ofNat (N + 1) k) b := fun b => by rw [← bits_put, hk]
    have bz : ∀ b, bits (N + 1) (put t.z k b) = update (bits (N + 1) t.z) (Fin.ofNat (N + 1) k) b := fun b => by rw [← bits_put, hk]
    have x : bits (N + 1) t.x (Fin.ofNat (N + 1) k) = t.x.testBit k := by rw [bits, hk]
    have z : bits (N + 1) t.z (Fin.ofNat (N + 1) k) = t.z.testBit k := by rw [bits, hk]
    have := red_one (Fin.ofNat (N + 1) k) l.mat l.scale.val (row l (t.x.testBit k) (t.z.testBit k)) (bits (N + 1) t.x) (bits (N + 1) t.z)
      (fun i j => by rw [x, z]; exact row_ok l ok.2 _ _ i j) f h
    simp only [tv, act, Gate.scale]
    rw [mul_left_comm, this, den, List.map_map, ← List.sum_map_mul_left]
    congr 1; refine List.map_congr_left fun r _ => ?_
    simp only [Function.comp_apply, tv, bx, bz, val_mul]; ring
  | cx c t =>
    simp only [Gate.fine, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at ok
    have hc : ((Fin.ofNat (N + 1) c : Fin (N + 1)) : ℕ) = c := Nat.mod_eq_of_lt (by omega)
    have ht : ((Fin.ofNat (N + 1) t : Fin (N + 1)) : ℕ) = t := Nat.mod_eq_of_lt (by omega)
    have ne : (Fin.ofNat (N + 1) c : Fin (N + 1)) ≠ Fin.ofNat (N + 1) t := fun e => ok.2 (by rw [← hc, ← ht, e])
    simp only [pull, den, List.map_map, Gate.scale, val_one, one_mul]
    congr 1; refine List.map_congr_left fun u _ => ?_
    have bx : ∀ b, bits (N + 1) (put u.x t b) = update (bits (N + 1) u.x) (Fin.ofNat (N + 1) t) b := fun b => by rw [← bits_put, ht]
    have bz : ∀ b, bits (N + 1) (put u.z c b) = update (bits (N + 1) u.z) (Fin.ofNat (N + 1) c) b := fun b => by rw [← bits_put, hc]
    simp only [Function.comp_apply, tv, act, red_cx ne, bx, bz]
    simp only [bits, hc, ht]

theorem den_close (i : Fin M) (T : Table) {f h : State (Fin M)} (hf : Blank i f) (hh : Blank i h) : den (close i T) f h = den T f h := by
  rw [close, den_tidy]
  induction T with
  | nil => rfl
  | cons t T ih =>
    rw [den_cons, ← ih, List.filter_cons]
    obtain ⟨b, c⟩ := red_blank hf hh (bits M t.x) (bits M t.z)
    cases hx : t.x.testBit i
    · simp only [Bool.not_false, if_true, List.map_cons, den_cons]
      congr 1
      simp only [tv]; rw [bits_put, c]
    · have : tv f h t = 0 := by rw [tv, b hx, mul_zero]
      simp [this]

theorem den_closeNew {seen : ℕ} (ks : List ℕ) (T : Table) {f h : State (Fin M)} (lt : ∀ k ∈ ks, k < M)
    (b : ∀ i : Fin M, (i : ℕ) ∈ ks → seen.testBit i = false → Blank i f ∧ Blank i h) : den (closeNew seen ks T) f h = den T f h := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have := ih (fun k hk => lt k (by simp [hk])) fun i hi => b i (by simp [hi])
    rw [closeNew, List.foldr_cons]
    split_ifs with s
    · exact this
    · obtain ⟨x, y⟩ := b ⟨k, lt k (by simp)⟩ (by simp) (by simpa using s)
      exact (den_close ⟨k, lt k (by simp)⟩ _ x y).trans this

/-! ## All steps -/

theorem mark_bit (ks : List ℕ) (i : ℕ) : ∀ seen : ℕ, (mark seen ks).testBit i = (seen.testBit i || decide (i ∈ ks)) := by
  induction ks with
  | nil => simp [mark]
  | cons k ks ih =>
    intro seen
    rw [mark, List.foldl_cons]
    refine (ih _).trans ?_
    by_cases e : k = i
    · subst e; simp [Nat.testBit_two_pow]
    · simp [Nat.testBit_two_pow, e, Ne.symm e]

theorem blank_act {N : ℕ} {g : Gate} (ok : g.fine N = true) {i : Fin (N + 1)} {f : State (Fin (N + 1))} (b : Blank i f) (h : (i : ℕ) ∉ g.wires) :
    Blank i (act N g f) := by
  intro r hr
  have ne : ∀ k ∈ g.wires, i ≠ (Fin.ofNat (N + 1) k : Fin (N + 1)) := fun k hk e => h (by
    have : ((Fin.ofNat (N + 1) k : Fin (N + 1)) : ℕ) = k := Nat.mod_eq_of_lt ((wire_lt ok hk).trans (Nat.lt_succ_self _))
    rw [e, this]; exact hk)
  cases g with
  | one k l =>
    show ∑ v, l.mat (r (Fin.ofNat (N + 1) k)) v * f (update r (Fin.ofNat (N + 1) k) v) = 0
    exact sum_eq_zero fun v _ => by rw [b _ (by rwa [update_of_ne (ne k (by simp [Gate.wires]))]), mul_zero]
  | cx c t => exact b _ (by rwa [update_of_ne (ne t (by simp [Gate.wires]))])

theorem size_cons (g : Gate) (L : List Gate) : (size (g :: L)).val = g.scale.val * (size L).val := by
  cases g <;> simp [size, Gate.scale, val_mul, val_one]
theorem size_append (P S : List Gate) : (size (P ++ S)).val = (size P).val * (size S).val := by
  induction P with
  | nil => simp [size, val_one]
  | cons g P ih => rw [List.cons_append, size_cons, size_cons, ih, mul_assoc]

theorem size_ne {N : ℕ} (L : List Gate) (ok : ∀ g ∈ L, g.fine N = true) : (size L).val ≠ 0 := by
  induction L with
  | nil => simp [size, val_one]
  | cons g L ih =>
    rw [size_cons]
    refine mul_ne_zero ?_ (ih fun g hg => ok g (by simp [hg]))
    have hr : r2 ≠ 0 := fun e => by have := r2_sq; rw [e] at this; simp at this
    have fine := ok g (by simp)
    cases g with
    | cx c t => simp [Gate.scale, val_one]
    | one k l =>
      simp only [Gate.fine, Bool.and_eq_true] at fine
      cases l with
      | turn p q =>
        have pos := turn_size (p := p) (q := q) (by simpa [Local.fine] using fine.2)
        simp only [Gate.scale, Local.scale, val_int]
        have : ((p : ℝ) * p + q * q) ≠ 0 := by rw [← _root_.pow_two, ← _root_.pow_two]; exact pos.ne'
        push_cast; exact_mod_cast this
      | _ => simp [Gate.scale, Local.scale, val_one, val_root, hr]

theorem den_back {N : ℕ} (L : List Gate) (ok : ∀ g ∈ L, g.fine N = true) : ∀ (seen : ℕ) (T : Table) (f h : State (Fin (N + 1))),
    (∀ i : Fin (N + 1), (∃ g ∈ L, (i : ℕ) ∈ g.wires) → seen.testBit i = false → Blank i f ∧ Blank i h) →
    den (back seen L T) f h = (size L).val * den T (run N L f) (run N L h) := by
  induction L with
  | nil => intros; simp [back, run, size, val_one]
  | cons g L ih =>
    intro seen T f h b
    have okg := ok g (by simp)
    have tail := ih (fun g hg => ok g (by simp [hg])) (mark seen g.wires) T (act N g f) (act N g h) fun i hi hs => by
      rw [mark_bit, Bool.or_eq_false_iff, decide_eq_false_iff_not] at hs
      obtain ⟨g', hg', e⟩ := hi
      obtain ⟨x, y⟩ := b i ⟨g', by simp [hg'], e⟩ hs.1
      exact ⟨blank_act okg x hs.2, blank_act okg y hs.2⟩
    rw [back, den_closeNew _ _ (fun k hk => (wire_lt okg hk).trans (Nat.lt_succ_self _)) fun i hi => b i ⟨g, by simp, hi⟩, den_pull okg, tail, run, run, size_cons, mul_assoc]

/-! ## Wires that a table does not speak of -/

def Off (k : ℕ) (T : Table) : Prop := ∀ t ∈ T, t.x.testBit k = false ∧ t.z.testBit k = false

theorem off_push {k : ℕ} {t : Term} {T : Table} (h : t.x.testBit k = false ∧ t.z.testBit k = false) (o : Off k T) : Off k (push t T) := by
  unfold push; split_ifs
  · exact o
  · intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    · exact h
    · exact o u hu

theorem off_squash {k : ℕ} (T : Table) : ∀ (t : Term) (out : Table), (t.x.testBit k = false ∧ t.z.testBit k = false) → Off k T → Off k out → Off k (squash t T out) := by
  induction T with
  | nil => intro t out h _ o; exact off_push h o
  | cons u T ih =>
    intro t out h o o'
    have oT : Off k T := fun v hv => o v (by simp [hv])
    rw [squash]; split_ifs
    · exact ih _ _ h oT o'
    · exact ih _ _ (o u (by simp)) oT (off_push h o')

theorem off_tidy {k : ℕ} {T : Table} (o : Off k T) : Off k (tidy T) := by
  have p : Off k (T.mergeSort Term.before) := fun t ht => o t ((List.mergeSort_perm T _).mem_iff.1 ht)
  unfold tidy
  revert p
  cases T.mergeSort Term.before with
  | nil => exact fun p => p
  | cons t T => exact fun p => off_squash T t [] (p t (by simp)) (fun u hu => p u (by simp [hu])) fun _ hu => by simp at hu

theorem off_pull {k : ℕ} {g : Gate} {T : Table} (hg : k ∉ g.wires) (o : Off k T) : Off k (pull g T) := by
  cases g with
  | one i l =>
    have ne : k ≠ i := fun e => hg (by simp [Gate.wires, e])
    refine off_tidy fun u hu => ?_
    obtain ⟨t, ht, hu⟩ := List.mem_flatMap.1 hu
    obtain ⟨r, _, rfl⟩ := List.mem_map.1 hu
    simp only [put_bit, if_neg ne]; exact o t ht
  | cx c g =>
    have n1 : k ≠ c := fun e => hg (by simp [Gate.wires, e])
    have n2 : k ≠ g := fun e => hg (by simp [Gate.wires, e])
    intro u hu
    obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hu
    simp only [put_bit, if_neg n1, if_neg n2]; exact o t ht

theorem off_close {k i : ℕ} {T : Table} (o : Off k T) : Off k (close i T) := by
  refine off_tidy fun u hu => ?_
  obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hu
  have := o t (List.mem_filter.1 ht).1
  refine ⟨this.1, ?_⟩
  simp only [put_bit]; split_ifs
  · rfl
  · exact this.2

theorem off_closeNew {k : ℕ} (seen : ℕ) (ks : List ℕ) {T : Table} (o : Off k T) : Off k (closeNew seen ks T) := by
  induction ks with
  | nil => exact o
  | cons i ks ih =>
    rw [closeNew, List.foldr_cons]; split_ifs
    · exact ih
    · exact off_close ih

theorem off_back {k : ℕ} (L : List Gate) (h : ∀ g ∈ L, k ∉ g.wires) {T : Table} (o : Off k T) : ∀ seen, Off k (back seen L T) := by
  induction L with
  | nil => exact fun _ => o
  | cons g L ih =>
    intro seen
    have := off_pull (h g (by simp)) (ih (fun g hg => h g (by simp [hg])) (mark seen g.wires))
    exact off_closeNew _ _ this

/-! ## The difference -/

theorem blank_run {N : ℕ} {i : Fin (N + 1)} (L : List Gate) (ok : ∀ g ∈ L, g.fine N = true) (h : ∀ g ∈ L, (i : ℕ) ∉ g.wires) :
    ∀ {f : State (Fin (N + 1))}, Blank i f → Blank i (run N L f) := by
  induction L with
  | nil => exact fun b => b
  | cons g L ih =>
    intro f b
    exact ih (fun g hg => ok g (by simp [hg])) (fun g hg => h g (by simp [hg])) (blank_act (ok g (by simp)) b (h g (by simp)))

theorem seen_bit (P : List Gate) (i : ℕ) : ∀ s : ℕ, (P.foldl (fun s g => mark s g.wires) s).testBit i = false → s.testBit i = false ∧ ∀ g ∈ P, i ∉ g.wires := by
  induction P with
  | nil => exact fun s h => ⟨h, by simp⟩
  | cons g P ih =>
    intro s h
    obtain ⟨a, b⟩ := ih _ h
    rw [mark_bit, Bool.or_eq_false_iff, decide_eq_false_iff_not] at a
    exact ⟨a.1, fun g' hg => by
      rcases List.mem_cons.1 hg with rfl | hg
      · exact a.2
      · exact b g' hg⟩

theorem blank_swp {R : Type} [DecidableEq R] {i j k : R} {f : State R} (b : Blank (Equiv.swap i j k) f) : Blank k (swp i j f) := fun r hr => b _ (by simpa using hr)

/-- **Reading with a fresh record in the place of `A`.** -/
theorem den_differ {A F : Fin M} (ne : A ≠ F) {T : Table} (o : Off F T) {f h : State (Fin M)} (hf : Blank F f) (hh : Blank F h) :
    den (differ A T) f h = den T f h - den T (swp A F f) (swp A F h) := by
  rw [differ, den_tidy, den_flatMap]
  induction T with
  | nil => simp [den]
  | cons t T ih =>
    obtain ⟨xF, zF⟩ := o t (by simp)
    rw [List.map_cons, List.sum_cons, ih fun t ht => o t (by simp [ht]), den_cons, den_cons]
    obtain ⟨b, _⟩ := red_blank hf hh (bits M t.x ∘ Equiv.swap A F) (bits M t.z ∘ Equiv.swap A F)
    have s : tv (swp A F f) (swp A F h) t = if t.x.testBit A then 0 else t.c.val * red (bits M t.x) (update (bits M t.z) A false) f h := by
      rw [tv, red_swp]
      split_ifs with c
      · rw [b (by simpa [bits] using c), mul_zero]
      · have e1 : bits M t.x ∘ Equiv.swap A F = bits M t.x := by
          funext k
          by_cases k1 : k = A
          · subst k1; simp [bits, xF, c]
          · by_cases k2 : k = F
            · subst k2; simp [bits, xF, c]
            · simp [Equiv.swap_apply_of_ne_of_ne k1 k2]
        have e2 : bits M t.z ∘ Equiv.swap A F = update (update (bits M t.z) A false) F (t.z.testBit A) := by
          funext k
          by_cases k1 : k = A
          · subst k1; simp [bits, zF, ne]
          · by_cases k2 : k = F
            · subst k2; simp [bits]
            · simp [Equiv.swap_apply_of_ne_of_ne k1 k2, k1, k2]
        rw [e1, e2, (red_blank hf hh _ _).2]
    rw [s]
    split_ifs with c d
    · simp [den]; ring
    · simp only [den, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, tv, val_neg, bits_put]; ring
    · have : update (bits M t.z) A false = bits M t.z := by
        rw [show false = bits M t.z A by simpa [bits] using Eq.symm (by simpa using d), update_eq_self]
      rw [this]; simp [den, tv]
end

/-! ## Tests of the signal -/

section
variable {P P' : Type} [Fintype P] [Fintype P']

/-- How much of the test `m` is found, over all final values of the records. `m s a` is the weight of going in as `a` and out as `s`. -/
noncomputable def odds (K : P → Matrix (Fin 2) (Fin 2) ℂ) (m : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := ∑ r, normSq (∑ s, ∑ a, m s a * K r s a)

/-- The signal goes in with the numbers `v` and is asked for `w`. All are complex. -/
noncomputable def single (v w : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ := fun s a => (starRingEnd ℂ) (w s) * v a
/-- The signal goes in together with a reference, in the joint state `v`, and both are asked for the joint answer `w`. -/
noncomputable def joint {X : Type} [Fintype X] (v w : Fin 2 → X → ℂ) : Matrix (Fin 2) (Fin 2) ℂ := fun s a => ∑ x, (starRingEnd ℂ) (w s x) * v a x

/-- No test of the signal alone tells the two apart. -/
def AgreeAlone (K : P → Matrix (Fin 2) (Fin 2) ℂ) (K' : P' → Matrix (Fin 2) (Fin 2) ℂ) : Prop := ∀ v w, odds K (single v w) = odds K' (single v w)
/-- No test tells them apart, also with a reference of any size that stayed outside. -/
def AgreeJointly (K : P → Matrix (Fin 2) (Fin 2) ℂ) (K' : P' → Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ∀ (X : Type) [Fintype X] (v w : Fin 2 → X → ℂ), odds K (joint v w) = odds K' (joint v w)

/-- All that the records leave of a signal map. -/
noncomputable def gram (K : P → Matrix (Fin 2) (Fin 2) ℂ) (s i t j : Fin 2) : ℂ := ∑ r, (starRingEnd ℂ) (K r s i) * K r t j
noncomputable def rd (a e : Bool) (K : P → Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) : ℂ := ∑ r, ∑ s, sgn e s * ((starRingEnd ℂ) (K r s i) * K r (fl a s) j)

theorem odds_gram (K : P → Matrix (Fin 2) (Fin 2) ℂ) (m : Matrix (Fin 2) (Fin 2) ℂ) :
    (odds K m : ℂ) = ∑ s, ∑ t, ∑ i, ∑ j, (starRingEnd ℂ) (m s i) * m t j * gram K s i t j := by
  simp only [odds, gram, ofReal_sum, normSq_eq_conj_mul_self, Fin.sum_univ_two, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => ?_
  simp only [map_add, map_mul]; ring

theorem rd_gram (a e : Bool) (K : P → Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) : rd a e K i j = ∑ s, sgn e s * gram K s i (fl a s) j := by
  simp only [rd, gram, mul_sum]; exact sum_comm

theorem gram_iff {K : P → Matrix (Fin 2) (Fin 2) ℂ} {K' : P' → Matrix (Fin 2) (Fin 2) ℂ} :
    (∀ s i t j, gram K s i t j = gram K' s i t j) ↔ ∀ a e i j, rd a e K i j = rd a e K' i j := by
  constructor
  · intro h a e i j; simp only [rd_gram, h]
  · intro h s i t j
    have two : (1 : Fin 2) + 1 = 0 := rfl
    have a := h false false i j
    have b := h false true i j
    have c := h true false i j
    have d := h true true i j
    simp [rd_gram, Fin.sum_univ_two, sgn, fl, two] at a b c d
    fin_cases s <;> fin_cases t <;> simp only [Fin.zero_eta, Fin.mk_one]
    · linear_combination (a + b) / 2
    · linear_combination (c + d) / 2
    · linear_combination (c - d) / 2
    · linear_combination (a - b) / 2

/-- A form is known from its values at four pairs. -/
theorem polar {M M' : Fin 2 → Fin 2 → ℂ} (h : ∀ v : Fin 2 → ℂ, ∑ i, ∑ j, (starRingEnd ℂ) (v i) * v j * M i j = ∑ i, ∑ j, (starRingEnd ℂ) (v i) * v j * M' i j) (i j : Fin 2) : M i j = M' i j := by
  have a := h ![1, 0]
  have b := h ![0, 1]
  have c := h ![1, 1]
  have d := h ![1, I]
  simp [Fin.sum_univ_two] at a b c d
  have ii := I_mul_I
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · exact a
  · linear_combination (c - a - b) / 2 - I / 2 * (d - a - b) + (M 0 1 - M' 0 1 - (M 1 0 - M' 1 0)) / 2 * ii
  · linear_combination (c - a - b) / 2 + I / 2 * (d - a - b) - (M 0 1 - M' 0 1 - (M 1 0 - M' 1 0)) / 2 * ii
  · exact b

/-- **With complex tests the signal alone shows all that there is.** -/
theorem alone_gram {K : P → Matrix (Fin 2) (Fin 2) ℂ} {K' : P' → Matrix (Fin 2) (Fin 2) ℂ} : AgreeAlone K K' ↔ ∀ s i t j, gram K s i t j = gram K' s i t j := by
  constructor
  · intro h s i t j
    refine polar (M := fun i j => gram K s i t j) (M' := fun i j => gram K' s i t j) (fun v => ?_) i j
    refine polar (M := fun s t => ∑ i, ∑ j, (starRingEnd ℂ) (v i) * v j * gram K s i t j) (M' := fun s t => ∑ i, ∑ j, (starRingEnd ℂ) (v i) * v j * gram K' s i t j) (fun u => ?_) s t
    have e := congrArg (fun x : ℝ => (x : ℂ)) (h v fun s => (starRingEnd ℂ) (u s))
    simp only [odds_gram, single, conj_conj, map_mul] at e
    simp only [mul_sum]
    refine Eq.trans ?_ (e.trans ?_)
    all_goals exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · intro h v w
    have : (odds K (single v w) : ℂ) = odds K' (single v w) := by simp only [odds_gram, h]
    exact_mod_cast this

/-- **So a reference adds nothing.** For real tests it does (`ReuseRule.jointly_iff`). -/
theorem jointly_alone {K : P → Matrix (Fin 2) (Fin 2) ℂ} {K' : P' → Matrix (Fin 2) (Fin 2) ℂ} : AgreeJointly K K' ↔ AgreeAlone K K' := by
  constructor
  · intro h v w
    have e : joint (fun a (_ : Unit) => v a) (fun s _ => w s) = single v w := by ext s a; simp [joint, single]
    rw [← e]; exact h Unit _ _
  · intro h X _ v w
    have : (odds K (joint v w) : ℂ) = odds K' (joint v w) := by simp only [odds_gram, alone_gram.1 h]
    exact_mod_cast this
end

/-! ## The start and the end of a circuit -/

section
variable {N : ℕ}

/-- The signal starts at `a`, and all records at `0`. -/
def start (a : Fin 2) : State (Fin (N + 1)) := fun r => if r = Fin.cons a 0 then 1 else 0

/-- The signal map that belongs to the final values `r` of the records. -/
def sent (F : Fin 2 → State (Fin (N + 1))) (r : Fin N → Fin 2) : Matrix (Fin 2) (Fin 2) ℂ := fun s a => F a (Fin.cons s r)

def consE : (Fin 2 × (Fin N → Fin 2)) ≃ (Fin (N + 1) → Fin 2) where
  toFun p := Fin.cons p.1 p.2
  invFun r := (r 0, Fin.tail r)
  left_inv p := by simp
  right_inv r := by simp

theorem den_one (a e : Bool) (F : Fin 2 → State (Fin (N + 1))) (i j : Fin 2) : den [⟨a.toNat, e.toNat, W.one⟩] (F i) (F j) = rd a e (sent F) i j := by
  have b : ∀ c : Bool, bits (N + 1) c.toNat = Fin.cons c fun _ => false := fun c => by
    funext k
    refine Fin.cases ?_ (fun k => ?_) k
    · cases c <;> simp [bits]
    · cases c <;> simp [bits, Nat.testBit_succ]
  simp only [den, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, tv, val_one, one_mul, red, b]
  rw [← consE.sum_comp, Fintype.sum_prod_type, sum_comm, rd]
  refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
  have h : (fun k : Fin (N + 1) => fl ((Fin.cons a fun _ => false : Fin (N + 1) → Bool) k) ((Fin.cons s r : Fin (N + 1) → Fin 2) k)) = Fin.cons (fl a s) r := by
    funext k
    refine Fin.cases ?_ (fun k => ?_) k <;> simp [fl]
  simp only [consE, Equiv.coe_fn_mk, h, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  simp [sgn, sent]

theorem red_start (x z : Fin (N + 1) → Bool) (i j : Fin 2) :
    red x z (start i) (start j) = if fl (x 0) i = j ∧ ∀ k : Fin N, x k.succ = false then sgn (z 0) i else 0 := by
  rw [red, sum_eq_single (Fin.cons i 0)]
  · have h : (fun k => fl (x k) ((Fin.cons i 0 : Fin (N + 1) → Fin 2) k)) = Fin.cons j 0 ↔ fl (x 0) i = j ∧ ∀ k : Fin N, x k.succ = false := by
      rw [funext_iff, Fin.forall_fin_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Pi.zero_apply]
      refine and_congr_right fun _ => forall_congr' fun k => ?_
      cases x k.succ <;> simp [fl]
    simp only [start, h, if_true, map_one, one_mul, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply]
    simp [sgn]
  · intro r _ hr; simp [start, hr]
  · simp

theorem coef_cons (t : Term) (T : Table) (a e : Bool) :
    (coef N (t :: T) a e).val = (if t.x.testBit 0 = a ∧ t.z.testBit 0 = e ∧ ∀ k : Fin N, bits (N + 1) t.x k.succ = false then t.c.val else 0) + (coef N T a e).val := by
  have b : ((List.range N).all fun j => !t.x.testBit (j + 1)) = true ↔ ∀ k : Fin N, bits (N + 1) t.x k.succ = false := by
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', bits, Fin.val_succ]
    exact ⟨fun h j => h j j.2, fun h j hj => h ⟨j, hj⟩⟩
  simp only [coef, List.filter_cons, Bool.and_eq_true, beq_iff_eq, b, and_assoc]
  split_ifs <;> simp [total, val_add]

theorem den_start (T : Table) (i j : Fin 2) : den (M := N + 1) T (start i) (start j) =
    if i = j then (coef N T false false).val + sgn true i * (coef N T false true).val else (coef N T true false).val + sgn true i * (coef N T true true).val := by
  induction T with
  | nil => simp [den, coef, total, val_zero]
  | cons t T ih =>
    rw [den_cons, ih, tv, red_start]
    simp only [coef_cons]
    have x0 : bits (N + 1) t.x 0 = t.x.testBit 0 := rfl
    have z0 : bits (N + 1) t.z 0 = t.z.testBit 0 := rfl
    rw [x0, z0]
    by_cases b : ∀ k : Fin N, bits (N + 1) t.x k.succ = false
    · simp only [b, implies_true, and_true]
      cases t.x.testBit 0 <;> cases t.z.testBit 0 <;> fin_cases i <;> fin_cases j <;> simp [fl, sgn] <;> ring
    · simp only [b, and_false, if_false]; simp

theorem four_zero (T : Table) : (four N T).zero = true ↔ ∀ i j, den (M := N + 1) T (start i) (start j) = 0 := by
  simp only [den_start, four, Four.zero, decide_eq_true_eq, ← val_eq_zero]
  constructor
  · rintro ⟨a, b, c, d⟩ i j; simp [a, b, c, d]
  · intro h
    have a := h 0 0
    have b := h 1 1
    have c := h 0 1
    have d := h 1 0
    simp [sgn] at a b c d
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (a + b) / 2
    · linear_combination (c + d) / 2
    · linear_combination (a - b) / 2
    · linear_combination (c - d) / 2
end

/-! ## The program is right -/

/-- The circuit as it is. -/
noncomputable def Case.reused (c : Case) (a : Fin 2) : State (Fin (c.N + 1)) := run c.N c.after (run c.N c.before (start a))
/-- The circuit with a fresh record: after the steps `before`, the record `A` and the blank wire `N` change places. Nothing touches the old record again. -/
noncomputable def Case.fresh (c : Case) (a : Fin 2) : State (Fin (c.N + 1)) :=
  run c.N c.after (swp (Fin.ofNat (c.N + 1) c.A) (Fin.last c.N) (run c.N c.before (start a)))

theorem fine_spec {c : Case} (h : c.fine = true) : c.A ≠ 0 ∧ c.A < c.N ∧ (∀ g ∈ c.before, g.fine c.N = true) ∧ ∀ g ∈ c.after, g.fine c.N = true := by
  simpa [Case.fine, and_assoc] using h

theorem blank_start {N : ℕ} (a : Fin 2) {k : Fin (N + 1)} (hk : k ≠ 0) : Blank k (start a) := fun r hr => if_neg fun e => hr (by
  rw [e]; obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 hk; simp)

/-- **Each table that the program makes is the difference of the two circuits**, seen by one test, times the sizes. -/
theorem change_rd {c : Case} (h : c.fine = true) (a e : Bool) (i j : Fin 2) :
    den (M := c.N + 1) (change c.before c.after c.A a e) (start i) (start j) = (size (c.before ++ c.after)).val * (rd a e (sent c.reused) i j - rd a e (sent c.fresh) i j) := by
  obtain ⟨A0, AN, hP, hS⟩ := fine_spec h
  have hA : ((Fin.ofNat (c.N + 1) c.A : Fin (c.N + 1)) : ℕ) = c.A := Nat.mod_eq_of_lt (by omega)
  have ne : (Fin.ofNat (c.N + 1) c.A : Fin (c.N + 1)) ≠ Fin.last c.N := fun e => by have := congrArg Fin.val e; rw [hA] at this; simp at this; omega
  have noF : ∀ g : Gate, g.fine c.N = true → c.N ∉ g.wires := fun g hg m => (wire_lt hg m).ne rfl
  have last0 : Fin.last c.N ≠ 0 := fun e => by have := congrArg Fin.val e; simp at this; omega
  set f := run c.N c.before (start i) with hf
  set f' := run c.N c.before (start j) with hf'
  set T := back (seenAfter c.before) c.after [⟨a.toNat, e.toNat, W.one⟩] with hT
  have seen : ∀ k : Fin (c.N + 1), (seenAfter c.before).testBit k = false → k ≠ 0 ∧ ∀ g ∈ c.before, (k : ℕ) ∉ g.wires := fun k hk => by
    obtain ⟨x, y⟩ := seen_bit _ _ _ hk
    exact ⟨fun e => by rw [e] at x; simp at x, y⟩
  have bl : ∀ k : Fin (c.N + 1), k ≠ 0 → (∀ g ∈ c.before, (k : ℕ) ∉ g.wires) → Blank k f ∧ Blank k f' := fun k hk no =>
    ⟨blank_run _ hP no (blank_start i hk), blank_run _ hP no (blank_start j hk)⟩
  have bF := bl (Fin.last c.N) last0 fun g hg => by simpa using noF g (hP g hg)
  have off : Off c.N T := off_back _ (fun g hg => noF g (hS g hg)) (fun t ht => by
    obtain ⟨n, hn⟩ : ∃ n, c.N = n + 1 := ⟨c.N - 1, by omega⟩
    simp only [List.mem_singleton] at ht
    subst ht; rw [hn]; cases a <;> cases e <;> simp [Nat.testBit_succ]) _
  have one := den_back c.after hS (seenAfter c.before) [⟨a.toNat, e.toNat, W.one⟩] f f' fun k _ hk => bl k (seen k hk).1 (seen k hk).2
  have two := den_back c.after hS (seenAfter c.before) [⟨a.toNat, e.toNat, W.one⟩] (swp (Fin.ofNat (c.N + 1) c.A) (Fin.last c.N) f) (swp (Fin.ofNat (c.N + 1) c.A) (Fin.last c.N) f')
    fun k hk hs => by
      obtain ⟨g, hg, hk⟩ := hk
      have kF : k ≠ Fin.last c.N := fun e => noF g (hS g hg) (by simpa [e] using hk)
      by_cases kA : k = Fin.ofNat (c.N + 1) c.A
      · subst kA
        exact ⟨blank_swp (by rw [Equiv.swap_apply_left]; exact bF.1), blank_swp (by rw [Equiv.swap_apply_left]; exact bF.2)⟩
      · have b := bl k (seen k hs).1 (seen k hs).2
        exact ⟨blank_swp (by rw [Equiv.swap_apply_of_ne_of_ne kA kF]; exact b.1), blank_swp (by rw [Equiv.swap_apply_of_ne_of_ne kA kF]; exact b.2)⟩
  rw [change, den_back c.before hP 1 _ _ _ fun k _ hk => ?_, ← hf, ← hf', ← hT]
  · have d := den_differ ne (T := T) (by simpa using off) bF.1 bF.2
    rw [hA] at d
    rw [d, hT, one, two, size_append]
    have x := den_one a e c.reused i j
    have y := den_one a e c.fresh i j
    rw [← x, ← y]
    simp only [Case.reused, Case.fresh, ← hf, ← hf']; ring
  · have : k ≠ 0 := fun e => by rw [e] at hk; simp at hk
    exact ⟨blank_start i this, blank_start j this⟩

theorem size_case {c : Case} (h : c.fine = true) : (size (c.before ++ c.after)).val ≠ 0 := by
  obtain ⟨_, _, hP, hS⟩ := fine_spec h
  exact size_ne (N := c.N) _ fun g hg => (List.mem_append.1 hg).elim (hP g) (hS g)

theorem zero_iff {c : Case} (h : c.fine = true) (a e : Bool) :
    (four c.N (change c.before c.after c.A a e)).zero = true ↔ ∀ i j, rd a e (sent c.reused) i j = rd a e (sent c.fresh) i j := by
  rw [four_zero]
  refine forall_congr' fun i => forall_congr' fun j => ?_
  rw [change_rd h, mul_eq_zero, or_iff_right (size_case h), sub_eq_zero]

theorem report_right {c : Case} (h : c.fine = true) : c.report.verdict = .retire ↔ AgreeAlone (sent c.reused) (sent c.fresh) := by
  have v : c.report.verdict = .retire ↔ c.report.n.zero = true ∧ c.report.x.zero = true ∧ c.report.z.zero = true ∧ c.report.j.zero = true := by
    rw [Report.verdict]; split_ifs <;> simp_all
  rw [v, alone_gram, gram_iff]
  simp only [Case.report, zero_iff h]
  constructor
  · rintro ⟨a, b, c, d⟩ x y
    cases x <;> cases y <;> assumption
  · intro g; exact ⟨g _ _, g _ _, g _ _, g _ _⟩

/-- **The program says `RETIRE` exactly when no test can tell the two circuits apart**, also with a reference. -/
theorem retire_right {c : Case} (h : c.fine = true) : classify c = some .retire ↔ AgreeJointly (sent c.reused) (sent c.fresh) := by
  rw [jointly_alone, ← report_right h, classify, if_pos h, Option.some.injEq]

/-- **It says `KEEP` exactly when a test of the signal alone can.** -/
theorem keep_right {c : Case} (h : c.fine = true) : classify c = some .keep ↔ ¬ AgreeAlone (sent c.reused) (sent c.fresh) := by
  rw [← report_right h, classify, if_pos h, Option.some.injEq]
  cases c.report.verdict <;> simp

/-- It answers exactly for the circuits that are fine: all wires are there, `CX` has two of them, no turn is `(0, 0)`, and `A` is a record. -/
theorem answers_iff (c : Case) : (classify c).isSome = true ↔ c.fine = true := by
  unfold classify; split_ifs with h <;> simp [h]

/-! ## The reported gaps are right -/

/-- The input, not divided by its size. -/
noncomputable def Input.vec : Input → Fin 2 → ℂ
  | .zero => ![1, 0]
  | .one => ![0, 1]
  | .plus => ![1, 1]
  | .minus => ![1, -1]
  | .plusI => ![1, I]
  | .minusI => ![1, -I]
def Input.size : Input → ℝ
  | .zero => 1
  | .one => 1
  | _ => 2
noncomputable def Outcome.vec : Outcome → Fin 2 → ℂ
  | .zero => ![1, 0]
  | .plus => ![1, 1]
  | .plusI => ![1, I]
def Outcome.size : Outcome → ℝ
  | .zero => 1
  | _ => 2

/-- The chance of an outcome. -/
noncomputable def chance {P : Type} [Fintype P] (K : P → Matrix (Fin 2) (Fin 2) ℂ) (v : Input) (o : Outcome) : ℝ := odds K (single v.vec o.vec) / (v.size * o.size)

theorem odds_rd {P : Type} [Fintype P] (K : P → Matrix (Fin 2) (Fin 2) ℂ) (v : Fin 2 → ℂ) (o : Outcome) :
    (odds K (single v o.vec) : ℂ) = ∑ i, ∑ j, (starRingEnd ℂ) (v i) * v j * ((o.size / 2 : ℝ) * (rd false false K i j + match o with
      | .zero => rd false true K i j
      | .plus => rd true false K i j
      | .plusI => -(I * rd true true K i j))) := by
  have two : (1 : Fin 2) + 1 = 0 := rfl
  have ii := I_mul_I
  rw [odds_gram]
  cases o <;> simp [rd_gram, single, Outcome.vec, Outcome.size, Fin.sum_univ_two, sgn, fl, two] <;> ring_nf <;> simp only [I_sq] <;> ring

theorem at_right {c : Case} (h : c.fine = true) (a e : Bool) (v : Input) :
    ((four c.N (change c.before c.after c.A a e)).at v).val * (v.size : ℂ) =
      (size (c.before ++ c.after)).val * ∑ i, ∑ j, (starRingEnd ℂ) (v.vec i) * v.vec j * (rd a e (sent c.reused) i j - rd a e (sent c.fresh) i j) := by
  have g := fun i j => change_rd h a e i j
  simp only [den_start] at g
  have g00 := g 0 0; have g01 := g 0 1; have g10 := g 1 0; have g11 := g 1 1
  simp [sgn] at g00 g01 g10 g11
  cases v <;> simp [Input.vec, Input.size, Four.at, four, val_add, val_neg, val_mul, val_i, Fin.sum_univ_two]
  · linear_combination g00
  · linear_combination g11
  · linear_combination g00 + g01 + g10 + g11
  · linear_combination g00 - g01 - g10 + g11
  · linear_combination g00 + I * g01 - I * g10 + g11
  · linear_combination g00 - I * g01 + I * g10 + g11

/-- **The reported number is the change of the chance**, with `A` minus with a fresh record, times twice the size. -/
theorem gap_right {c : Case} (h : c.fine = true) (v : Input) (o : Outcome) :
    (c.report.gap v o).val = 2 * (size (c.before ++ c.after)).val * ((chance (sent c.reused) v o - chance (sent c.fresh) v o : ℝ) : ℂ) := by
  have n := at_right h false false v
  have x := at_right h true false v
  have z := at_right h false true v
  have j := at_right h true true v
  have vs : (v.size : ℂ) ≠ 0 := by cases v <;> simp [Input.size]
  have os : (o.size : ℂ) ≠ 0 := by cases o <;> simp [Outcome.size]
  refine mul_right_cancel₀ vs ?_
  have e : (2 * (size (c.before ++ c.after)).val * ((chance (sent c.reused) v o - chance (sent c.fresh) v o : ℝ) : ℂ)) * v.size =
      2 * (size (c.before ++ c.after)).val * ((odds (sent c.reused) (single v.vec o.vec) : ℂ) - odds (sent c.fresh) (single v.vec o.vec)) / o.size := by
    push_cast [chance]; field_simp
  rw [e, odds_rd, odds_rd, eq_div_iff os]
  simp only [Fin.sum_univ_two] at n x z j ⊢
  cases o <;> simp only [Report.gap, Case.report, val_add, val_neg, val_mul, val_i] <;> push_cast
  · linear_combination (Outcome.zero.size : ℂ) * (n + z)
  · linear_combination (Outcome.plus.size : ℂ) * (n + x)
  · linear_combination (Outcome.plusI.size : ℂ) * (n - I * j)

end Distinctions.RetireGates
