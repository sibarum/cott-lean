import Distinctions.Couplings

/-!
# A twist that one pair cannot have

An orientation in space is a step up to any multiple that is not `0`, so `x` and `-x` are the same orientation. A loop
of steps that multiplies to a negative number comes back to its orientation with a twist.

* With one pair, or any steps that commute, the square `x`, `y`, back by `x`, back by `y` cancels (`square_cancels`).
* With two coupled pairs, two half turns `a` and `b` give `-1` (`square_twists`), whichever way each half turn is taken.
  So the twist is settled although neither half turn is.
* Once round is a twist and twice round is not (`once_round`, `twice_round`). Twice round can be undone gradually, by
  tilting the second turn until it runs backwards, and every loop on the way closes (`tilt`, `tilted`). With one pair
  there is nothing to tilt into (`no_tilt`).

This is known: it is how rotations in space lie under the unit quaternions.
-/

namespace Distinctions

/-- **When steps commute, a square cancels**, whatever the steps are. -/
theorem square_cancels {A : Type*} [CommRing A] {x x' y y' : A} (hx : x * x' = 1) (hy : y * y' = 1) :
    x * y * x' * y' = 1 := by
  linear_combination y * y' * hx + hy

namespace Coupled

variable {A : Type*} [Ring A] {a b : A}

/-- **Two half turns make a square that twists**, whichever way each is taken. Going back by `x` is `-x`. -/
theorem square_twists (h : Coupled 0 1 0 1 0 a b) {x y : A} (hx : x = a ∨ x = -a) (hy : y = b ∨ y = -b) :
    x * y * -x * -y = -1 := by
  obtain ⟨ha, hb, hab⟩ := quaternion_anticommute h
  have key : a * b * a * b = -1 := by
    have e : a * b * a * b = a * (b * a) * b := by noncomm_ring
    rw [e, eq_neg_of_add_eq_zero_right (by rw [hab]; simp : a * b + b * a = 0)]
    rw [show a * -(a * b) * b = -((a * a) * (b * b)) by noncomm_ring, ha, hb]; simp
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simpa using key

/-- Any half turn in the plane of `a` and `b`, at any size. -/
theorem tilt (h : Coupled 0 1 0 1 0 a b) (q p : ℤ) :
    (q • a + p • b) * (q • a + p • b) = -((q ^ 2 + p ^ 2) • (1 : A)) := by
  obtain ⟨ha, hb, hab⟩ := quaternion_anticommute h
  simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, ha, hb, hab]
  module

end Coupled

/-- Four quarter turns, at any size: `n` is a half turn of size `c`. -/
theorem once_round {A : Type*} [Ring A] {n : A} {c : ℤ} (h : n * n = -(c ^ 2 • (1 : A))) :
    (c • 1 + n) ^ 4 = -((4 * c ^ 4) • (1 : A)) := by
  have h2 : (c • 1 + n) ^ 2 = (2 * c) • n := by
    rw [sq, mul_add, add_mul, add_mul, h]
    simp only [smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  rw [show 4 = 2 * 2 from rfl, pow_mul, h2, sq, smul_mul_smul_comm, h]
  module

/-- **Once round about one half turn and once about another is no twist**, however the second is tilted. -/
theorem tilted {A : Type*} [Ring A] {m n : A} {c : ℤ} (hm : m * m = -(c ^ 2 • (1 : A)))
    (hn : n * n = -(c ^ 2 • (1 : A))) : (c • 1 + m) ^ 4 * (c • 1 + n) ^ 4 = (16 * c ^ 8) • (1 : A) := by
  rw [once_round hm, once_round hn, neg_mul_neg, smul_mul_smul_comm, one_mul]
  module

/-- Untilted, that is twice round. -/
theorem twice_round {A : Type*} [Ring A] {n : A} {c : ℤ} (h : n * n = -(c ^ 2 • (1 : A))) :
    (c • 1 + n) ^ 8 = (16 * c ^ 8) • (1 : A) := by
  rw [show 8 = 4 + 4 from rfl, pow_add, tilted h h]

/-- **With one pair there is nothing to tilt into**: a half turn is `a` or `-a`. -/
theorem no_tilt {A : Type*} [CommRing A] [IsDomain A] {a n : A} (ha : a * a = -1) (hn : n * n = -1) :
    n = a ∨ n = -a := mul_self_eq_mul_self_iff.1 (hn.trans ha.symm)

end Distinctions
