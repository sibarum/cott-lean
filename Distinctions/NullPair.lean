import Distinctions.Couplings
import Mathlib.Algebra.Module.Torsion.Free
import Mathlib.Tactic.NoncommRing

/-!
# One null pair holds every opened pair

Two values that square to `0`, with `a * b + b * a = 1`. Whole-number combinations of them, and of their product,
close to any whole sum and product. In particular they give a quarter turn, a second root of one, an idempotent and
the golden ratio. This is expected, since such a pair makes the two by two matrices.
-/

namespace Distinctions

namespace NullPair

variable {A : Type*} [Ring A] {a b : A}

/-- The side of a pair with sum `s` and product `p`, made from a null pair. -/
def side (a b : A) (s p : ℤ) : A := s • (b * a) - p • a + b

/-- What a null pair allows one to rewrite. -/
theorem rules (h : Coupled 0 0 0 0 1 a b) :
    a * a = 0 ∧ b * b = 0 ∧ a * b = 1 - b * a ∧ a * b * a = a ∧ b * a * b = b := by
  obtain ⟨h₁, h₂, h₃⟩ := Coupled.fermion_iff.1 h
  have h₄ : a * b = 1 - b * a := eq_sub_of_add_eq h₃
  refine ⟨h₁, h₂, h₄, ?_, ?_⟩
  · rw [h₄, sub_mul, one_mul, mul_assoc, h₁, mul_zero, sub_zero]
  · rw [mul_assoc, h₄, mul_sub, mul_one, ← mul_assoc, h₂, zero_mul, sub_zero]

/-- **Every whole sum and product is opened inside one null pair.** The two sides are `side` and `s - side`. -/
theorem opens (h : Coupled 0 0 0 0 1 a b) (s p : ℤ) :
    side a b s p + (s • 1 - side a b s p) = s • (1 : A) ∧
      side a b s p * (s • 1 - side a b s p) = p • (1 : A) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := rules h
  refine ⟨add_sub_cancel _ _, ?_⟩
  have e₁ : b * a * (b * a) = b * a := by rw [← mul_assoc, h₅]
  have e₂ : b * a * a = 0 := by rw [mul_assoc, h₁, mul_zero]
  have e₃ : a * (b * a) = a := by rw [← mul_assoc, h₄]
  have e₄ : b * (b * a) = 0 := by rw [← mul_assoc, h₂, zero_mul]
  simp only [side, mul_sub, mul_add, add_mul, sub_mul, smul_mul_assoc, mul_smul_comm, mul_one, h₁, h₂, h₃, h₅, e₁, e₂,
    e₃, e₄]
  module

/-- **Nothing collapses**: the new side is no whole number, nor is any multiple of it. -/
theorem independent [Nontrivial A] [IsAddTorsionFree A] (h : Coupled 0 0 0 0 1 a b) (s p : ℤ) {x y : ℤ}
    (hxy : x • (1 : A) + y • side a b s p = 0) : x = 0 ∧ y = 0 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := rules h
  have ha : a ≠ 0 := by
    rintro rfl
    simp at h₃
  have e : a * (x • (1 : A) + y • side a b s p) * a = y • a := by
    simp only [side, mul_add, mul_sub, add_mul, sub_mul, smul_mul_assoc, mul_smul_comm, mul_one, h₁, h₄, zero_mul,
      ← mul_assoc]
    simp
  rw [hxy, mul_zero, zero_mul] at e
  have hy : y = 0 := (smul_eq_zero.1 e.symm).resolve_right ha
  subst hy
  rw [zero_smul, add_zero] at hxy
  exact ⟨(smul_eq_zero.1 hxy).resolve_right one_ne_zero, rfl⟩

/-- An idempotent. -/
theorem idempotent (h : Coupled 0 0 0 0 1 a b) : a * b * (a * b) = a * b := by
  rw [← mul_assoc, (rules h).2.2.2.1]

/-- A second root of one. -/
theorem root_of_one (h : Coupled 0 0 0 0 1 a b) : (a * b - b * a) * (a * b - b * a) = 1 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := rules h
  have e₁ : b * a * (b * a) = b * a := by rw [← mul_assoc, h₅]
  rw [h₃]
  simp only [mul_sub, sub_mul, one_mul, mul_one, e₁]
  abel

/-- A quarter turn. -/
theorem quarter (h : Coupled 0 0 0 0 1 a b) : (b - a) * (b - a) = -1 := by
  obtain ⟨h₁, h₂, h₃, -, -⟩ := rules h
  simp only [mul_sub, sub_mul, h₁, h₂, h₃]
  abel

/-- The golden ratio. -/
theorem golden (h : Coupled 0 0 0 0 1 a b) : (a + b + a * b) * (a + b + a * b) = a + b + a * b + 1 := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := rules h
  have e₁ : b * a * (b * a) = b * a := by rw [← mul_assoc, h₅]
  have e₂ : b * a * a = 0 := by rw [mul_assoc, h₁, mul_zero]
  have e₃ : a * (b * a) = a := by rw [← mul_assoc, h₄]
  have e₄ : b * (b * a) = 0 := by rw [← mul_assoc, h₂, zero_mul]
  simp only [h₃, mul_add, add_mul, mul_sub, sub_mul, mul_one, one_mul, h₁, h₂, h₅, e₁, e₂, e₃, e₄]
  abel

end NullPair

end Distinctions
