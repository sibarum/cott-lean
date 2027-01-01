import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A third of a turn and two halves

Two loops of `+` and `×` describe a quark: one holds a third of a turn, the other its left and right halves `u` and `v`.
The searches in `tools/quark-loop` look for the smallest graph that has both. Here are the steps that can be proved.

* `third`: `a + b = c`, `a b = k`, `c c = k` force `b / a` to be a third of a turn. No number is typed in.
* `halves`: the two halves give `A B = m m`, where `A = E - p` and `B = E + p`.
* `third_iff`: in that loop `A` and `B` are a third of a turn apart exactly when `E` is half of `m`, up to its sign.
* `not_both`: a quark that moves has real `A` and `B`. Then they are never a third apart. One loop cannot hold both.
* `turn_passes`: turn `u` by any factor, and `v` must turn by the same one.
* `any_factor`: every factor is allowed. So the loop of the halves picks no charge, and does not ask for thirds.
-/

namespace AlgebraicPhysics.OneLoop

/-- Three nodes, and no number typed in, force a third of a turn. -/
theorem third {a b c k : ℂ} (sum : a + b = c) (prod : a * b = k) (square : c * c = k) (ha : a ≠ 0) :
    (b / a) ^ 3 = 1 ∧ b / a ≠ 1 := by
  have h : a ^ 2 + a * b + b ^ 2 = 0 := by
    subst sum; linear_combination square - prod
  constructor
  · rw [div_pow, div_eq_one_iff_eq (pow_ne_zero 3 ha)]
    linear_combination (b - a) * h
  · intro e
    rw [div_eq_one_iff_eq ha] at e
    subst e
    have : 3 * b ^ 2 = 0 := by linear_combination h
    simp_all

/-- Going round the loop of the halves. -/
theorem halves {A B m u v : ℂ} (left : A * u = m * v) (right : B * v = m * u) (hu : u ≠ 0) (hv : v ≠ 0) :
    A * B = m * m :=
  mul_right_cancel₀ (mul_ne_zero hu hv) (by linear_combination B * v * left + m * v * right)

/-- `A² + A B + B² = 0` says that `A` and `B` are a third of a turn apart. -/
theorem third_iff {A B m E : ℂ} (sum : A + B = 2 * E) (prod : A * B = m * m) :
    A ^ 2 + A * B + B ^ 2 = 0 ↔ (2 * E) ^ 2 = m ^ 2 := by
  constructor <;> intro h
  · rw [← sum]; linear_combination h + prod
  · rw [← sum] at h; linear_combination h - prod

/-- Real `A` and `B`, as for anything that moves, are never a third of a turn apart. -/
theorem not_both {A B : ℝ} (hA : A ≠ 0) : A ^ 2 + A * B + B ^ 2 ≠ 0 := by
  have : 0 < A ^ 2 := by positivity
  nlinarith [sq_nonneg (A + 2 * B)]

/-- What turns one half turns the other alike. -/
theorem turn_passes {A m u v u' v' x : ℂ} (before : A * u = m * v) (after : A * u' = m * v') (turn : u' = x * u)
    (hm : m ≠ 0) : v' = x * v :=
  mul_left_cancel₀ hm (by subst turn; linear_combination x * before - after)

/-- Any factor whatever turns a pair of halves into another one. -/
theorem any_factor {A B m u v : ℂ} (left : A * u = m * v) (right : B * v = m * u) (x : ℂ) :
    A * (x * u) = m * (x * v) ∧ B * (x * v) = m * (x * u) :=
  ⟨by linear_combination x * left, by linear_combination x * right⟩

end AlgebraicPhysics.OneLoop
