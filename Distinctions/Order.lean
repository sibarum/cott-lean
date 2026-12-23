import Distinctions.Trunk
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Order without decimals

Two ways to compare values with no approximation. Powers of counting numbers are compared by counting. And among the
real numbers, `x ≤ y` says that a graph can be completed.
-/

namespace Distinctions

open Wiring

/-- **Powers are ordered by counting.** `x` is `m` to the power `(a - b) / q` and `y` is `n` to the power `(c - d) / t`,
each given by its graph. Which is smaller is a comparison of two counting numbers. -/
theorem lt_iff_count {m n : ℕ} (hm : 0 < m) (hn : 0 < n) {a b q c d t : ℕ} (hq : q ≠ 0) (ht : t ≠ 0) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) (h₁ : (fraction .polarize a b q).Allows (· * ·) (m : ℝ) x)
    (h₂ : (fraction .polarize c d t).Allows (· * ·) (n : ℝ) y) :
    x < y ↔ m ^ (a * t) * n ^ (d * q) < n ^ (c * q) * m ^ (b * t) := by
  rw [fraction_times] at h₁ h₂
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have e₁ : x ^ (q * t) * (m : ℝ) ^ (b * t) = (m : ℝ) ^ (a * t) := by
    rw [pow_mul, pow_mul, ← mul_pow, h₁, ← pow_mul]
  have e₂ : y ^ (q * t) * (n : ℝ) ^ (d * q) = (n : ℝ) ^ (c * q) := by
    rw [mul_comm q t, pow_mul, pow_mul, ← mul_pow, h₂, ← pow_mul]
  have hP : (0 : ℝ) < (m : ℝ) ^ (b * t) * (n : ℝ) ^ (d * q) := by positivity
  have key : ((m ^ (a * t) * n ^ (d * q) : ℕ) : ℝ) < ((n ^ (c * q) * m ^ (b * t) : ℕ) : ℝ) ↔ x < y := by
    push_cast
    rw [← e₁, ← e₂, show x ^ (q * t) * (m : ℝ) ^ (b * t) * (n : ℝ) ^ (d * q) =
        x ^ (q * t) * ((m : ℝ) ^ (b * t) * (n : ℝ) ^ (d * q)) by ring,
      show y ^ (q * t) * (n : ℝ) ^ (d * q) * (m : ℝ) ^ (b * t) =
        y ^ (q * t) * ((m : ℝ) ^ (b * t) * (n : ℝ) ^ (d * q)) by ring,
      mul_lt_mul_iff_left₀ hP]
    exact pow_lt_pow_iff_left₀ hx.le hy.le (Nat.mul_ne_zero hq ht)
  rw [← key, Nat.cast_lt]

/-- `√5` comes before `2 ^ (7/6)`, because `125` comes before `128`. -/
theorem sqrt_five_lt {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h₁ : (fraction .polarize 1 0 2).Allows (· * ·) (5 : ℝ) x)
    (h₂ : (fraction .polarize 7 0 6).Allows (· * ·) (2 : ℝ) y) : x < y :=
  (lt_iff_count (m := 5) (n := 2) (q := 2) (t := 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hx hy
    (by exact_mod_cast h₁) (by exact_mod_cast h₂)).2 (by norm_num)

/-! ## Order as a graph -/

/-- `x + z * z = y`, with nothing said of `z`. -/
def atMost : Wiring .line .line :=
  ((pad _).seq ((straight _).beside (drop.back.seq (branch.seq times)))).seq plus

theorem atMost_allows {K : Type*} [CommRing K] (x y : K) :
    atMost.Allows (· * ·) x y ↔ ∃ z, x + z * z = y := by
  simp only [atMost, Allows, Prod.exists]
  constructor
  · rintro ⟨_, _, ⟨_, _, rfl, rfl, z, -, _, _, ⟨rfl, rfl⟩, rfl⟩, h⟩
    exact ⟨_, h⟩
  · rintro ⟨z, h⟩
    exact ⟨x, z * z, ⟨x, PUnit.unit, rfl, rfl, z, trivial, z, z, ⟨rfl, rfl⟩, rfl⟩, h⟩

/-- **Among the real numbers, order is whether this graph can be completed.** -/
theorem atMost_real (x y : ℝ) : atMost.Allows (· * ·) x y ↔ x ≤ y := by
  rw [atMost_allows]
  constructor
  · rintro ⟨z, rfl⟩
    linarith [mul_self_nonneg z]
  · intro h
    exact ⟨√(y - x), by rw [Real.mul_self_sqrt (sub_nonneg.2 h)]; ring⟩

/-- **Among the complex numbers it always can**, so the same graph orders nothing. -/
theorem atMost_complex (x y : ℂ) : atMost.Allows (· * ·) x y := by
  rw [atMost_allows]
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_eq_mul_self (y - x)
  exact ⟨z, by rw [← hz]; ring⟩

end Distinctions
