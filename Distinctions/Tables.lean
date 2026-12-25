import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Tables

Values that rest on pairs and loops are sums of products of sides, with fractions in front. Multiplying by such a value takes each product to such a
sum, and that makes a square table of fractions. `values` in `Algebra.java` works out a polynomial from it.

* **The value is a zero of that polynomial**, under every choice of sides (`table_zero`).
* **The rounds in the Java give that polynomial** (`rounds_right`). The method is known, from Faddeev and LeVerrier.
-/

namespace Distinctions.Ledger.Exact

open Polynomial Matrix

/-! ## The polynomial that a value is a zero of -/

section Table

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **A value is a zero of the polynomial of its table.** The table `t` says what `x` times each product of sides comes to, in those products. `β` is
what the products come to under one choice of sides, and the empty product comes to `1`. -/
theorem table_zero {F L : Type*} [Field F] [Field L] [Algebra F L] (t : Matrix ι ι F) {β : ι → L} {i₀ : ι} (one : β i₀ = 1) {x : L}
    (h : ∀ j, x * β j = ∑ i, algebraMap F L (t i j) * β i) : aeval x t.charpoly = 0 := by
  rw [aeval_def, ← eval_map, ← charpoly_map, eval_charpoly, ← exists_vecMul_eq_zero_iff]
  refine ⟨β, fun c => one_ne_zero (α := L) (by rw [← one, c]; rfl), ?_⟩
  ext j
  rw [vecMul_sub, Pi.sub_apply, Pi.zero_apply, sub_eq_zero]
  have : (β ᵥ* (scalar ι) x) j = x * β j := by simp [scalar_apply, vecMul_diagonal, mul_comm]
  rw [this, h j]
  simp [vecMul, dotProduct, mul_comm]

variable {F : Type*} [Field F]

/-- The slope of the polynomial of a table is the diagonal of what undoes it, added up. -/
theorem slope_adjugate (A : Matrix ι ι F) : derivative A.charpoly = trace (adjugate (charmatrix A)) := by
  have row : ∀ i, (charmatrix A).updateRow i (Pi.single i 1) = (charmatrix A).updateRow i fun j => derivative (charmatrix A i j) := by
    intro i
    congr 1
    ext1 j
    by_cases h : i = j
    · subst h; simp [charmatrix_apply_eq]
    · simp [charmatrix_apply_ne _ _ _ h, Ne.symm h]
  simp only [trace, diag, adjugate_apply, row]
  rw [charpoly, ← det_transpose, det_apply', map_sum]
  simp only [← det_transpose (updateRow _ _ _)]
  simp only [det_apply', transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.mul_sum, derivative_mul, derivative_intCast, zero_mul, zero_add, derivative_prod_finset]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), mul_comm, updateRow_self]
  congr 1
  exact Finset.prod_congr rfl fun k hk => by rw [updateRow_ne (Finset.ne_of_mem_erase hk)]

/-- What stands before `X ^ j` in what undoes `X - A`. -/
noncomputable def part (A : Matrix ι ι F) (j : ℕ) : Matrix ι ι F := of fun a b => (adjugate (charmatrix A) a b).coeff j

/-- `X - A` times what undoes it, one place at a time. -/
theorem undo (A : Matrix ι ι F) (a b : ι) : X * adjugate (charmatrix A) a b - ∑ c, C (A a c) * adjugate (charmatrix A) c b =
    A.charpoly * C ((1 : Matrix ι ι F) a b) := by
  have h := congrArg (fun m : Matrix ι ι F[X] => m a b) (mul_adjugate (charmatrix A))
  simp only [Matrix.mul_apply, charmatrix_apply, sub_mul, Finset.sum_sub_distrib, Matrix.smul_apply, smul_eq_mul] at h
  rw [← Matrix.mul_apply, diagonal_mul] at h
  rw [h, charpoly]
  by_cases ab : a = b <;> simp [Matrix.one_apply, ab]

theorem part_step (A : Matrix ι ι F) (j : ℕ) : part A j = A * part A (j + 1) + A.charpoly.coeff (j + 1) • (1 : Matrix ι ι F) := by
  ext a b
  have h := congrArg (fun p => coeff p (j + 1)) (undo A a b)
  simp only [coeff_sub, coeff_X_mul, finsetSum_coeff, coeff_C_mul, coeff_mul_C] at h
  simp only [part, of_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination h

theorem part_zero (A : Matrix ι ι F) : A * part A 0 = -(A.charpoly.coeff 0 • (1 : Matrix ι ι F)) := by
  ext a b
  have h := congrArg (fun p => coeff p 0) (undo A a b)
  simp only [coeff_sub, coeff_X_mul_zero, finsetSum_coeff, coeff_C_mul, coeff_mul_C] at h
  simp only [part, of_apply, Matrix.neg_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination -h

theorem part_trace (A : Matrix ι ι F) (j : ℕ) : trace (part A j) = A.charpoly.coeff (j + 1) * (j + 1) := by
  rw [← coeff_derivative, slope_adjugate, trace, trace, finsetSum_coeff]
  rfl

omit [Fintype ι] [DecidableEq ι] in
/-- Far enough up, nothing is left of any of finitely many polynomials. -/
theorem far_zero [Finite ι] (P : Matrix ι ι F[X]) : ∃ b, ∀ k, b ≤ k → ∀ a c, (P a c).coeff k = 0 := by
  cases nonempty_fintype ι
  refine ⟨(∑ a, ∑ c, (P a c).natDegree) + 1, fun k hk a c => coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt ?_ hk)⟩
  exact (Finset.single_le_sum (f := fun c => (P a c).natDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)).trans
    (Finset.single_le_sum (f := fun a => ∑ c, (P a c).natDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))

theorem part_high (A : Matrix ι ι F) {j : ℕ} (hj : Fintype.card ι ≤ j) : part A j = 0 := by
  obtain ⟨b, hb⟩ : ∃ b, ∀ k, b ≤ k → part A k = 0 := by
    obtain ⟨b, hb⟩ := far_zero (adjugate (charmatrix A))
    exact ⟨b, fun k hk => by ext a c; exact hb k hk a c⟩
  have down : ∀ m k, b ≤ k + m → Fintype.card ι ≤ k → part A k = 0 := by
    intro m
    induction m with
    | zero => exact fun k h _ => hb k h
    | succ m ih =>
      intro k h hk
      rw [part_step, ih (k + 1) (by omega) (by omega), mul_zero, zero_add, coeff_eq_zero_of_natDegree_lt, zero_smul]
      rw [charpoly_natDegree_eq_dim]; omega
  exact down b j (by omega) hj

/-- The rounds of `values` in `Algebra.java`: after `k` of them, the `k`-th coefficient from the top, and the table that goes with it. -/
def rounds (A : Matrix ι ι F) : ℕ → F × Matrix ι ι F
  | 0 => (1, 0)
  | k + 1 =>
    let m := A * (rounds A k).2 + (rounds A k).1 • (1 : Matrix ι ι F)
    (trace (A * m) / -((k : F) + 1), m)

/-- **The rounds work out the polynomial.** This is the method of Faddeev and LeVerrier. -/
theorem rounds_right [CharZero F] (A : Matrix ι ι F) {k : ℕ} (hk : k ≤ Fintype.card ι) :
    rounds A k = (A.charpoly.coeff (Fintype.card ι - k), part A (Fintype.card ι - k)) := by
  induction k with
  | zero =>
    have m := charpoly_monic A
    rw [Monic, leadingCoeff, charpoly_natDegree_eq_dim] at m
    rw [Nat.sub_zero, m, part_high A le_rfl]; rfl
  | succ k ih =>
    obtain ⟨j, hj⟩ : ∃ j, Fintype.card ι = j + (k + 1) := ⟨_, (Nat.sub_add_cancel hk).symm⟩
    have e1 : Fintype.card ι - k = j + 1 := by omega
    have e2 : Fintype.card ι - (k + 1) = j := by omega
    rw [e1] at ih
    simp only [rounds]
    rw [ih (by omega), e2]
    simp only
    rw [← part_step]
    refine Prod.ext ?_ rfl
    have k0 : (k : F) + 1 ≠ 0 := by exact_mod_cast k.succ_ne_zero
    have card : (Fintype.card ι : F) = j + (k + 1) := by rw [hj]; push_cast; ring
    change trace (A * part A j) / -((k : F) + 1) = A.charpoly.coeff j
    rw [div_eq_iff (neg_ne_zero.2 k0)]
    rcases j with _ | j
    · rw [part_zero, trace_neg, trace_smul, trace_one, card, smul_eq_mul]; push_cast; ring
    · have := congrArg trace (part_step A j)
      rw [trace_add, trace_smul, trace_one, part_trace, card, smul_eq_mul] at this
      push_cast at this
      linear_combination -this

end Table

end Distinctions.Ledger.Exact
