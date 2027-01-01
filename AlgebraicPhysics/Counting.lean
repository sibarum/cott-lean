import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic

/-!
# What keeps count of ends

The sketch of a proton joins three ends at a joint, the determinant. It says that a turn is only a new name if its own determinant is `1`. In nature the number of ends less the number of opposite ends never
changes. Here is how much of that the sketch gives.

* **Two ends at a joint act as one opposite end** (`two_as_opposite`), if only turns of determinant `1` are names. So nothing in the names tells two ends from one opposite end.
* **Turn every end by the same number `z`, and the two are told apart** (`told_apart`), unless `z³ = 1`.
* **What the names keep.** If renaming does not change the number of a graph, and the number is not `0`, then:
  * with thirds of a turn as names, ends less opposite ends is a multiple of `3` (`thirds_keep`), and no more than that (`thirds_lose`);
  * with half a turn as well, a multiple of `6` (`sixths_keep`);
  * with every turn, the two are equal (`all_keep`). So ends are never made or lost, only together with opposite ends.
* **Joints then come with opposite joints** (`joints_pair`): a graph in which three ends disappear at a joint, and no opposite joint gives them back, has the number `0`.

All of this is known in physics: a symmetry and what it keeps are two sides of one thing. So that every turn is a name is **not a reason** for the count. It says the same in another way (`all_iff`).
Assumed: the turn is the same for all ends of the whole graph, and an opposite end turns the other way.
-/

namespace AlgebraicPhysics.Counting

open Matrix

section Joint

variable {K : Type*} [Field K]

/-- Three ends at a joint. -/
def joint (a b c : Fin 3 → K) : K := a ⬝ᵥ (b ⨯₃ c)

/-- A turn of all three multiplies the joint by the joint of the turn. -/
theorem joint_turn (M : Matrix (Fin 3) (Fin 3) K) (a b c : Fin 3 → K) :
    joint (M *ᵥ a) (M *ᵥ b) (M *ᵥ c) = M.det * joint a b c := by
  simp only [joint, cross_apply, det_fin_three, mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- **Two ends at a joint leave what an opposite end is.** An opposite end `w` turns so that `Mᵀ w'` is `w`. With determinant `1` the two turned ends do the same. -/
theorem two_as_opposite (M : Matrix (Fin 3) (Fin 3) K) (hM : M.det = 1) (a b : Fin 3 → K) :
    Mᵀ *ᵥ ((M *ᵥ a) ⨯₃ (M *ᵥ b)) = a ⨯₃ b := by
  have h : Mᵀ *ᵥ ((M *ᵥ a) ⨯₃ (M *ᵥ b)) = M.det • (a ⨯₃ b) := by
    ext i
    fin_cases i <;>
    · simp only [cross_apply, det_fin_three, mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      ring
  rw [h, hM, one_smul]

/-- **A turn by one number tells two ends from an opposite one**, unless three of it are nothing. -/
theorem told_apart {z : K} (hz : z ≠ 0) {a b : Fin 3 → K} (hab : a ⨯₃ b ≠ 0) :
    (z • a) ⨯₃ (z • b) = z⁻¹ • (a ⨯₃ b) ↔ z ^ 3 = 1 := by
  have h : (z • a) ⨯₃ (z • b) = (z * z) • (a ⨯₃ b) := by simp [smul_smul]
  rw [h]
  constructor
  · intro e
    have e' : (z * z - z⁻¹) • (a ⨯₃ b) = 0 := by rw [sub_smul, e, sub_self]
    rcases smul_eq_zero.mp e' with e' | e'
    · have : z * z = z⁻¹ := sub_eq_zero.mp e'
      rw [pow_succ, sq, this, inv_mul_cancel₀ hz]
    · exact absurd e' hab
  · intro e
    congr 1
    exact eq_inv_of_mul_eq_one_left (by rw [← e]; ring)

end Joint

section Count

/-- Renaming by `z` does not change the number `W` of a graph with `k` ends and `m` opposite ones. -/
def Same (W z : ℂ) (k m : ℕ) : Prop := z ^ k * (z⁻¹) ^ m * W = W

theorem same_iff {W z : ℂ} (hW : W ≠ 0) (hz : z ≠ 0) (k m : ℕ) : Same W z k m ↔ z ^ ((k : ℤ) - m) = 1 := by
  rw [Same, mul_eq_right₀ hW, zpow_sub₀ hz, zpow_natCast, zpow_natCast, inv_pow, div_eq_mul_inv]

/-- A name that is an `n`-th part of a turn keeps the count up to multiples of `n`. -/
theorem part_keeps {W z : ℂ} {n : ℕ} [NeZero n] (hz : IsPrimitiveRoot z n) (hW : W ≠ 0) (k m : ℕ) :
    Same W z k m ↔ (n : ℤ) ∣ (k : ℤ) - m := by
  rw [same_iff hW (hz.ne_zero (NeZero.ne n)), hz.zpow_eq_one_iff_dvd]

/-- **Thirds keep the count up to threes.** -/
theorem thirds_keep {W z : ℂ} (hz : IsPrimitiveRoot z 3) (hW : W ≠ 0) {k m : ℕ} (h : Same W z k m) : (3 : ℤ) ∣ (k : ℤ) - m :=
  (part_keeps hz hW k m).mp h

/-- **And no more**: three ends may turn into nothing. An opposite end that leaves counts as an end that enters, so two ends may also turn into an opposite one. -/
theorem thirds_lose {z : ℂ} (hz : IsPrimitiveRoot z 3) (W : ℂ) : Same W z 3 0 := by simp [Same, hz.pow_eq_one]

/-- With half a turn as a name too, the count is kept up to sixes. -/
theorem sixths_keep {W z : ℂ} (hz : IsPrimitiveRoot z 3) (hW : W ≠ 0) {k m : ℕ} (h : Same W z k m) (h2 : Same W (-1) k m) :
    (6 : ℤ) ∣ (k : ℤ) - m := by
  have a := thirds_keep hz hW h
  have b : ((2 : ℕ) : ℤ) ∣ (k : ℤ) - m := (part_keeps (IsPrimitiveRoot.neg_one 0 (by norm_num)) hW k m).mp h2
  push_cast at b
  omega

/-- **With every turn as a name, a graph whose number is not `0` has as many ends as opposite ones**, and the other way round. -/
theorem all_iff {W : ℂ} (hW : W ≠ 0) (k m : ℕ) : (∀ z : ℂ, ‖z‖ = 1 → Same W z k m) ↔ k = m := by
  constructor
  · intro h
    by_contra hne
    have root := Complex.isPrimitiveRoot_exp (k + m + 1) (by omega)
    have : NeZero (k + m + 1) := ⟨by omega⟩
    have d := (part_keeps root hW k m).mp (h _ (root.norm'_eq_one (by omega)))
    have ne : (k : ℤ) - m ≠ 0 := by omega
    have := Int.le_of_dvd (abs_pos.mpr ne) ((dvd_abs _ _).mpr d)
    have : |(k : ℤ) - m| ≤ k + m := by rw [abs_le]; constructor <;> omega
    push_cast at *
    omega
  · rintro rfl z hz
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz
    rw [same_iff hW hz0]; simp

/-- The count is kept. -/
theorem all_keep {W : ℂ} (hW : W ≠ 0) {k m : ℕ} (h : ∀ z : ℂ, ‖z‖ = 1 → Same W z k m) : k = m := (all_iff hW k m).mp h

/-- **Joints come with opposite joints**, or the number is `0`. Each takes up three ends. -/
theorem joints_pair {W : ℂ} {j o : ℕ} (h : ∀ z : ℂ, ‖z‖ = 1 → Same W z (3 * j) (3 * o)) : W = 0 ∨ j = o := by
  by_cases hW : W = 0
  · exact Or.inl hW
  · exact Or.inr (by have := all_keep hW h; omega)

/-- With thirds only, a joint without its opposite may stay. -/
theorem joint_alone {z : ℂ} (hz : IsPrimitiveRoot z 3) (j o : ℕ) (W : ℂ) : Same W z (3 * j) (3 * o) := by
  simp [Same, pow_mul, hz.pow_eq_one]

end Count

end AlgebraicPhysics.Counting
