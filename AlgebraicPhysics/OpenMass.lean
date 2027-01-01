import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.Ring.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# The mass as two open ports

The halves of a quark are `A u = x v` and `B v = y u`, with `u` left, `v` right, and `x`, `y` the two places where the
mass stands. `OneLoop.turn_passes` says that a mass which is a plain number turns both halves alike. The weak force turns
only the left one. The searches are in `tools/quark-loop/open_mass.py`.

* `one_port`: if both places are one port, the left half can turn alone by half a turn only.
* `two_ports`: with two ports that turn oppositely any turn is allowed, and the mass `x y` stays.
* `same_gap`: if all kinds share the pair, crossed for up and neutrino, then up and down differ in charge by just as
  much as neutrino and electron.
* `thirds`: if that is `1`, and two ups and a down make a whole number, then charges are whole thirds.

This is known physics (the mass from the Higgs field), written as `+` and `×`.
-/

namespace AlgebraicPhysics.OpenMass

/-- One port in both places: the left half can only change its sign. -/
theorem one_port {A B m m' u v s : ℂ} (left : A * u = m * v) (right : B * v = m * u)
    (left' : A * (s * u) = m' * v) (right' : B * v = m' * (s * u)) (hu : u ≠ 0) (hv : v ≠ 0) (hm : m ≠ 0) :
    s ^ 2 = 1 := by
  have e1 : m' = s * m := mul_right_cancel₀ hv (by linear_combination s * left - left')
  have e2 : m * u * (s ^ 2 - 1) = 0 := by subst e1; linear_combination right - right'
  have := (mul_eq_zero.mp e2).resolve_left (mul_ne_zero hm hu)
  linear_combination this

/-- Two ports that turn oppositely: any turn of the left half alone, and the same mass. -/
theorem two_ports {A B x y u v s : ℂ} (left : A * u = x * v) (right : B * v = y * u) (hs : s ≠ 0) :
    A * (s * u) = (s * x) * v ∧ B * v = (y / s) * (s * u) ∧ (s * x) * (y / s) = x * y := by
  refine ⟨by linear_combination s * left, ?_, ?_⟩
  · rw [right]; field_simp
  · field_simp

/-- One pair for every mass: `h` is what the pair carries, `q` and `l` what the left halves carry. -/
theorem same_gap {q l h up down neutrino electron : ℚ} (hu : up = q + h) (hd : down = q - h)
    (hn : neutrino = l + h) (he : electron = l - h) : up - down = neutrino - electron := by
  subst hu hd hn he; ring

/-- Thirds of a charge, from a gap of one and a joint of three that is whole. -/
theorem thirds {up down : ℚ} {n : ℤ} (gap : up - down = 1) (whole : 2 * up + down = n) :
    up = (n + 1 : ℤ) / 3 ∧ down = (n - 2 : ℤ) / 3 := by
  push_cast; constructor <;> linarith

/-- With a neutral one-up-two-downs, they are `2/3` and `-1/3`. -/
theorem neutron {up down : ℚ} (gap : up - down = 1) (neutral : up + 2 * down = 0) : up = 2 / 3 ∧ down = -1 / 3 := by
  constructor <;> linarith

end AlgebraicPhysics.OpenMass
