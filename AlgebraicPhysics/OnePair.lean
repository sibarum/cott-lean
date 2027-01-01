import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module

/-!
# A quark's halves and its mass from one pair of ports

Two ports `a` and `b`, where the order of a product matters, with `a a = 0`, `b b = 0` and `a b + b a = 1`.

* `halves`: `a b` and `b a` are kept by `×`, add to `1` and multiply to `0`. They are the left and the right half.
* `carry`: `a` carries the right half to the left, and `b` the left to the right.
* `einstein`: the energy `P (a b - b a) + x a + y b` has the square `P² + x y`. So `x y` is the mass squared.
* `left_turn`: turning the left half alone by `z` turns `x` by `z` and `y` by `1/z`.
* `mix`: the halves stay apart exactly as far as `x` and `y` are zero.

`OpenMass.lean` had to ask for two mass ports that turn oppositely. Here they come with the halves. This is Dirac's
equation in one direction, which is known physics.
-/

namespace AlgebraicPhysics.OnePair

variable {A : Type*} [Ring A] {a b : A}

theorem aba (ha : a * a = 0) (h : a * b + b * a = 1) : a * b * a = a := by
  have : a * b = 1 - b * a := eq_sub_of_add_eq h
  rw [this, sub_mul, one_mul, mul_assoc, ha, mul_zero, sub_zero]

theorem bab (hb : b * b = 0) (h : a * b + b * a = 1) : b * a * b = b := by
  have : b * a = 1 - a * b := eq_sub_of_add_eq' h
  rw [this, sub_mul, one_mul, mul_assoc, hb, mul_zero, sub_zero]

theorem halves (ha : a * a = 0) (hb : b * b = 0) (h : a * b + b * a = 1) :
    (a * b) * (a * b) = a * b ∧ (b * a) * (b * a) = b * a ∧ (a * b) * (b * a) = 0 ∧ (b * a) * (a * b) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← mul_assoc, aba ha h]
  · rw [← mul_assoc, bab hb h]
  · rw [mul_assoc, ← mul_assoc b, hb, zero_mul, mul_zero]
  · rw [mul_assoc, ← mul_assoc a, ha, zero_mul, mul_zero]

theorem carry (ha : a * a = 0) (hb : b * b = 0) (h : a * b + b * a = 1) :
    (a * b) * a = a ∧ a * (b * a) = a ∧ (b * a) * b = b ∧ b * (a * b) = b := by
  refine ⟨aba ha h, ?_, bab hb h, ?_⟩
  · rw [← mul_assoc, aba ha h]
  · rw [← mul_assoc, bab hb h]

variable [Algebra ℂ A]

/-- Motion `P`, and the mass pair `x`, `y`. -/
def energy (a b : A) (P x y : ℂ) : A := P • (a * b) - P • (b * a) + x • a + y • b

theorem einstein (ha : a * a = 0) (hb : b * b = 0) (h : a * b + b * a = 1) (P x y : ℂ) :
    energy a b P x y * energy a b P x y = (P ^ 2 + x * y) • (1 : A) := by
  obtain ⟨h1, h2, h3, h4⟩ := halves ha hb h
  obtain ⟨c1, c2, c3, c4⟩ := carry ha hb h
  have z1 : a * b * b = 0 := by rw [mul_assoc, hb, mul_zero]
  have z2 : b * a * a = 0 := by rw [mul_assoc, ha, mul_zero]
  have z3 : a * (a * b) = 0 := by rw [← mul_assoc, ha, zero_mul]
  have z4 : b * (b * a) = 0 := by rw [← mul_assoc, hb, zero_mul]
  rw [← h]
  simp only [energy, mul_add, add_mul, mul_sub, sub_mul, smul_mul_smul_comm, h1, h2, h3, h4, c1, c2, c3, c4, z1, z2,
    z3, z4, ha, hb]
  module

theorem left_turn (ha : a * a = 0) (hb : b * b = 0) (h : a * b + b * a = 1) (P x y z : ℂ) (hz : z ≠ 0) :
    (z • (a * b) + b * a) * energy a b P x y = energy a b P (z * x) (y / z) * (z • (a * b) + b * a) := by
  obtain ⟨h1, h2, h3, h4⟩ := halves ha hb h
  obtain ⟨c1, c2, c3, c4⟩ := carry ha hb h
  have z1 : a * b * b = 0 := by rw [mul_assoc, hb, mul_zero]
  have z2 : b * a * a = 0 := by rw [mul_assoc, ha, mul_zero]
  have z3 : a * (a * b) = 0 := by rw [← mul_assoc, ha, zero_mul]
  have z4 : b * (b * a) = 0 := by rw [← mul_assoc, hb, zero_mul]
  simp only [energy, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, h1, h2, h3, h4,
    c1, c2, c3, c4, z1, z2, z3, z4, smul_zero]
  have e : z • (y / z) • b = y • b := by rw [smul_smul, mul_div_cancel₀ y hz]
  simp only [smul_add, e, add_zero, zero_add, sub_zero, zero_sub]
  module

theorem mix (ha : a * a = 0) (hb : b * b = 0) (h : a * b + b * a = 1) (P x y : ℂ) :
    (a * b) * energy a b P x y - energy a b P x y * (a * b) = x • a - y • b := by
  obtain ⟨h1, h2, h3, h4⟩ := halves ha hb h
  obtain ⟨c1, c2, c3, c4⟩ := carry ha hb h
  have z1 : a * b * b = 0 := by rw [mul_assoc, hb, mul_zero]
  have z3 : a * (a * b) = 0 := by rw [← mul_assoc, ha, zero_mul]
  simp only [energy, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, h1, h3, h4,
    c1, c4, z1, z3, smul_zero]
  module

end AlgebraicPhysics.OnePair
