import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Three links that balance

A link is held as a pair `(p, q)` of complex numbers. Its place is `(2 p q*, |p|² − |q|²)`, a point of space at
distance `|p|² + |q|²`. Turning `p` and `q` together moves no place: that is the hidden turn.

Three ends are joined to one point by a link each. Each two links are compared by `meet`, and `round` goes round all
three. The joint is taken to multiply. One that adds pairs is not treated here.

## What is proved

* `round_turn`: **the hidden turns can be renamed away**. Turn each link by its own amount, and `round` stays.
* `round_star`: three links that pull equally hard and balance give `round = −(t₁ t₂ t₃)/8`, where the `t` are their
  lengths. So for links of any lengths and directions, and any hidden turns, **the sign is `−1`** (`sign_star`).
* `round_loop`: the pairs `(1, 1)`, `(1, x)`, `(1, y)`, with `x + y = −1` and `x y = 1`, give exactly `−1`. These are the
  two numbers of the loop that an end on triples carries.

This is known mathematics: the phase is Pancharatnam's, half the solid angle that the three directions enclose, which is
half of a sphere when they balance.
-/

open Complex ComplexConjugate

namespace AlgebraicPhysics.Star

/-- A link, as a pair. -/
abbrev Link := ℂ × ℂ

/-- How far the link reaches: `|p|² + |q|²`. -/
def length (u : Link) : ℝ := normSq u.1 + normSq u.2

/-- The third coordinate of the place, `|p|² − |q|²`. -/
def height (u : Link) : ℝ := normSq u.1 - normSq u.2

/-- The other two coordinates of the place, as `x + i y = 2 p q*`. -/
noncomputable def across (u : Link) : ℂ := 2 * u.1 * conj u.2

/-- Both parts turned by the same `a`. -/
def turn (a : ℂ) (u : Link) : Link := (a * u.1, a * u.2)

/-- Two links compared. -/
noncomputable def meet (u v : Link) : ℂ := u.1 * conj v.1 + u.2 * conj v.2

/-- Round three links and back. -/
noncomputable def round (u v w : Link) : ℂ := meet u v * meet v w * meet w u

/-- The three pulls, each of size `1` along its link, add up to nothing. -/
def Balanced (u v w : Link) : Prop :=
  height u / length u + height v / length v + height w / length w = 0 ∧
    across u / length u + across v / length v + across w / length w = 0

/-! ## Hidden turns -/

theorem length_turn {a : ℂ} (ha : normSq a = 1) (u : Link) : length (turn a u) = length u := by
  simp [length, turn, ha]

theorem height_turn {a : ℂ} (ha : normSq a = 1) (u : Link) : height (turn a u) = height u := by
  simp [height, turn, ha]

theorem unit_mul_conj {a : ℂ} (ha : normSq a = 1) : a * conj a = 1 := by
  rw [mul_conj, ha, ofReal_one]

theorem across_turn {a : ℂ} (ha : normSq a = 1) (u : Link) : across (turn a u) = across u := by
  simp only [across, turn, map_mul]
  linear_combination 2 * u.1 * conj u.2 * unit_mul_conj ha

/-- **Each link may be turned by its own amount, and going round does not notice.** -/
theorem round_turn {a b c : ℂ} (ha : normSq a = 1) (hb : normSq b = 1) (hc : normSq c = 1) (u v w : Link) :
    round (turn a u) (turn b v) (turn c w) = round u v w := by
  have h : round (turn a u) (turn b v) (turn c w) = (a * conj a) * (b * conj b) * (c * conj c) * round u v w := by
    simp only [round, meet, turn, map_mul]; ring
  rw [h, unit_mul_conj ha, unit_mul_conj hb, unit_mul_conj hc]; ring

/-! ## Three that balance -/

/-- The algebra: three pairs `(a, b)` with partners `(A, B)`, each of size `1`, that together are the same in every
direction. -/
theorem core {a b c d e f A B C D E F : ℂ}
    (h₁ : a * A + b * B = 1) (h₂ : c * C + d * D = 1) (h₃ : e * E + f * F = 1)
    (p : a * A + c * C + e * E = 3 / 2) (q : b * B + d * D + f * F = 3 / 2)
    (r : a * B + c * D + e * F = 0) (s : A * b + C * d + E * f = 0) :
    (a * C + b * D) * (c * E + d * F) * (e * A + f * B) = -(1 / 8) := by
  have back : (c * E + d * F) * (e * A + f * B) = -(1 / 2) * (c * A + d * B) := by
    linear_combination c * A * p + d * B * q + d * A * r + c * B * s - (c * A + d * B) * h₁ - (c * A + d * B) * h₂
  -- Each link against all three: the sizes of the comparisons add up to `1/2` in twos, so each is `1/4`.
  have one : (a * C + b * D) * (c * A + d * B) + (a * E + b * F) * (e * A + f * B) = 1 / 2 := by
    linear_combination a * A * p + b * B * q + b * A * r + a * B * s + (3 / 2 - 1 - (a * A + b * B)) * h₁
  have two : (a * C + b * D) * (c * A + d * B) + (c * E + d * F) * (e * C + f * D) = 1 / 2 := by
    linear_combination c * C * p + d * D * q + d * C * r + c * D * s + (3 / 2 - 1 - (c * C + d * D)) * h₂
  have three : (a * E + b * F) * (e * A + f * B) + (c * E + d * F) * (e * C + f * D) = 1 / 2 := by
    linear_combination e * E * p + f * F * q + f * E * r + e * F * s + (3 / 2 - 1 - (e * E + f * F)) * h₃
  linear_combination (a * C + b * D) * back - 1 / 4 * one - 1 / 4 * two + 1 / 4 * three

/-- **Three links that pull equally hard and balance** go round to minus an eighth of the product of their lengths. -/
theorem round_star {u v w : Link} (hu : length u ≠ 0) (hv : length v ≠ 0) (hw : length w ≠ 0) (h : Balanced u v w) :
    round u v w = -(length u * length v * length w / 8 : ℝ) := by
  obtain ⟨hh, ha⟩ := h
  have cu : (length u : ℂ) ≠ 0 := ofReal_ne_zero.mpr hu
  have cv : (length v : ℂ) ≠ 0 := ofReal_ne_zero.mpr hv
  have cw : (length w : ℂ) ≠ 0 := ofReal_ne_zero.mpr hw
  have size (x : Link) : x.1 * conj x.1 + x.2 * conj x.2 = length x := by
    simp only [length, mul_conj, ofReal_add]
  have high (x : Link) : x.1 * conj x.1 - x.2 * conj x.2 = height x := by
    simp only [height, mul_conj, ofReal_sub]
  have unit (x : Link) (hx : (length x : ℂ) ≠ 0) :
      x.1 * (conj x.1 / length x) + x.2 * (conj x.2 / length x) = 1 := by
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, size, div_self hx]
  have tall (x : Link) : x.1 * (conj x.1 / length x) - x.2 * (conj x.2 / length x) = height x / length x := by
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, high]
  have hh' : (height u / length u + height v / length v + height w / length w : ℂ) = 0 := by exact_mod_cast hh
  have ha' := congrArg conj ha
  simp only [across, map_add, map_div₀, map_mul, conj_conj, conj_ofReal, map_zero, map_ofNat] at ha ha'
  have key := core (unit u cu) (unit v cv) (unit w cw)
    (by linear_combination (unit u cu + unit v cv + unit w cw + tall u + tall v + tall w + hh') / 2)
    (by linear_combination (unit u cu + unit v cv + unit w cw - tall u - tall v - tall w - hh') / 2)
    (by linear_combination ha / 2) (by linear_combination ha' / 2)
  have whole : round u v w = length u * length v * length w *
      ((u.1 * (conj v.1 / length v) + u.2 * (conj v.2 / length v)) *
        (v.1 * (conj w.1 / length w) + v.2 * (conj w.2 / length w)) *
        (w.1 * (conj u.1 / length u) + w.2 * (conj u.2 / length u))) := by
    simp only [round, meet]; field_simp
  rw [whole, key]; push_cast; ring

theorem length_nonneg (u : Link) : 0 ≤ length u := add_nonneg (normSq_nonneg _) (normSq_nonneg _)

/-- **The sign is `−1`**, whatever the lengths, the directions and the hidden turns. -/
theorem sign_star {a b c : ℂ} (ha : normSq a = 1) (hb : normSq b = 1) (hc : normSq c = 1) {u v w : Link}
    (hu : length u ≠ 0) (hv : length v ≠ 0) (hw : length w ≠ 0) (h : Balanced u v w) :
    ∃ r : ℝ, 0 < r ∧ round (turn a u) (turn b v) (turn c w) = -1 * (r : ℂ) := by
  have pos (x : Link) (hx : length x ≠ 0) : 0 < length x := lt_of_le_of_ne (length_nonneg x) hx.symm
  refine ⟨length u * length v * length w / 8, by have := pos u hu; have := pos v hv; have := pos w hw; positivity, ?_⟩
  rw [round_turn ha hb hc, round_star hu hv hw h]; push_cast; ring

/-! ## The star made of the loop of an end on triples -/

/-- The two numbers of the loop `x + y = −1`, `x y = 1` are each other's partners. -/
theorem loop_conj {x y : ℂ} (hs : x + y = -1) (hp : x * y = 1) : conj x = y ∧ conj y = x := by
  have hy : y = -1 - x := by linear_combination hs
  subst hy
  have im : x.im * (2 * x.re + 1) = 0 := by
    have := congrArg Complex.im hp; simp at this; linear_combination -this
  have re : x.re * (-1 - x.re) + x.im * x.im = 1 := by
    have := congrArg Complex.re hp; simp at this; linear_combination this
  have half : 2 * x.re + 1 = 0 := by
    rcases mul_eq_zero.mp im with h | h
    · rw [h] at re; nlinarith [sq_nonneg (2 * x.re + 1)]
    · exact h
  constructor <;> apply Complex.ext <;> simp <;> linarith

theorem round_loop {x y : ℂ} (hs : x + y = -1) (hp : x * y = 1) : round (1, 1) (1, x) (1, y) = -1 := by
  obtain ⟨hx, hy⟩ := loop_conj hs hp
  simp only [round, meet, hx, hy, map_one, one_mul, mul_one]
  have hy' : y = -1 - x := by linear_combination hs
  subst hy'
  linear_combination -(x ^ 2 - x + 1) * hp

/-- They balance, and each has length `2`. -/
theorem balanced_loop {x y : ℂ} (hs : x + y = -1) (hp : x * y = 1) :
    Balanced (1, 1) (1, x) (1, y) ∧ length (1, x) = 2 ∧ length (1, y) = 2 := by
  obtain ⟨hx, hy⟩ := loop_conj hs hp
  have nx : normSq x = 1 := by
    have := mul_conj x; rw [hx, hp] at this; exact_mod_cast this.symm
  have ny : normSq y = 1 := by
    have := mul_conj y; rw [hy, mul_comm, hp] at this; exact_mod_cast this.symm
  refine ⟨⟨by simp [height, nx, ny], ?_⟩, by simp [length, nx]; norm_num, by simp [length, ny]; norm_num⟩
  simp only [across, length, hx, hy, nx, ny, map_one, mul_one]
  push_cast
  linear_combination hs

end AlgebraicPhysics.Star
