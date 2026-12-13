import AlgebraicPhysics.Spinor
import AlgebraicPhysics.Zero

/-!
# Spinors that carry orders of `ε`

Stage 4 of the hypothesis document's "Space: the tessarine as a spinor (3+1)": its paragraph "Scalars
carry orders of magnitude". A shared order in `z₊` and `z₋` is the spinor's scale; a difference in order
puts the direction infinitesimally near a pole; the poles are the shadows of those directions.

`Zero.lean`'s values are rational functions in `ε` over `ℚ`, real coefficients only, so this file has
two parts.

## The real slice, over `Zero.lean`'s values

A real spinor `(ψ₀, ψ₁)` has components in `V`, with any number of terms.

* `ord_scale`, `dirOrd_scale`: scaling by `s ≠ 0` adds `ord s` to both orders and leaves the
  **direction's order** `ord ψ₀ − ord ψ₁` unchanged. The shared order is scale, which the direction
  never sees.
* `ord_ratio`: the direction `ψ₀/ψ₁` has order `ord ψ₀ − ord ψ₁`: positive, it is infinitesimal (the
  direction is infinitesimally near `0`); negative, it is infinite (near `∞`).
* `ray_orders`: the light ray has `T + Z = 2ψ₀²`, `T − Z = 2ψ₁²`, `X = 2ψ₀ψ₁`, of orders `2·ord ψ₀`,
  `2·ord ψ₁` and `ord ψ₀ + ord ψ₁`. With direction order `d > 0`, `X` sits `d` orders below `T − Z`:
  the ray leans off the pole by an angle of order `ε^d`.
* `ord_ε_zpow`, `ord_term`: a term `c·εⁿ` (`c ≠ 0` an integer) has order `n`, so the leading terms of
  the second part are `Zero.lean`'s orders.

## Full spinors, by leading terms

A `Term` is `c·εⁿ` with `c` a Gaussian integer, kept as the pair `(c, n)`; a spinor's components are
read by their leading terms. Its **shadow** is the standard direction it is infinitesimally close to:
`(0 : 1)` when `ψ₀` is of higher order (near `0`), `(1 : 0)` when `ψ₁` is (near `∞`), and `(c₀ : c₁)`
when the orders agree.

* `shadow_scale`: scaling by any term, of any order, does not move the shadow.
* `shadow_act`: every finite tessarine commutes with taking shadows. It fixes both poles, and moves a
  finite shadow as it moves the direction (Stage 1).
* `dirOrd_tdiag`: an element `diag(a, b)` with term entries shifts the direction's order by
  `ord a − ord b`.
* `headlight`: the boost `diag(ω, 1)`, Doppler factor `ω`, sends every finite direction to the pole `∞`:
  the headlight effect of a boost at `v → c`. Only directions already near `0`, at order at least 1,
  keep a finite or `0` shadow.
-/

namespace AlgebraicPhysics.Orders

open Motion Spinor _root_.AlgebraicPhysics.Zero

/-! ## The real slice, over `Zero.lean`'s values -/

/-- The order of a real spinor's direction. -/
noncomputable def dirOrd (ψ₀ ψ₁ : V) : ℤ := ord ψ₀ - ord ψ₁

theorem ord_inv' {x : V} (hx : x ≠ 0) : ord x⁻¹ = -ord x := by
  have h := ord_mul hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, ord_one] at h
  linarith

theorem ord_scale {s x : V} (hs : s ≠ 0) (hx : x ≠ 0) : ord (s * x) = ord s + ord x := ord_mul hs hx

/-- **The shared order is scale**: the direction's order does not see it. -/
theorem dirOrd_scale {s ψ₀ ψ₁ : V} (hs : s ≠ 0) (h₀ : ψ₀ ≠ 0) (h₁ : ψ₁ ≠ 0) :
    dirOrd (s * ψ₀) (s * ψ₁) = dirOrd ψ₀ ψ₁ := by
  rw [dirOrd, dirOrd, ord_mul hs h₀, ord_mul hs h₁]; ring

/-- The direction `ψ₀/ψ₁` has the direction's order. -/
theorem ord_ratio {ψ₀ ψ₁ : V} (h₀ : ψ₀ ≠ 0) (h₁ : ψ₁ ≠ 0) : ord (ψ₀ / ψ₁) = dirOrd ψ₀ ψ₁ := by
  rw [div_eq_mul_inv, ord_mul h₀ (inv_ne_zero h₁), ord_inv' h₁, dirOrd]; ring

theorem ord_two : ord (2 : V) = 0 := by
  have : (2 : V) = RatFunc.C 2 := by simp
  rw [this, ord, RatFunc.intDegree_C, neg_zero]

/-- The light ray of a real spinor: `T + Z = 2ψ₀²`, `T − Z = 2ψ₁²`, `X = 2ψ₀ψ₁`, and their orders. -/
theorem ray_orders {ψ₀ ψ₁ : V} (h₀ : ψ₀ ≠ 0) (h₁ : ψ₁ ≠ 0) :
    ord (2 * ψ₀ ^ 2) = 2 * ord ψ₀ ∧ ord (2 * ψ₁ ^ 2) = 2 * ord ψ₁ ∧
      ord (2 * (ψ₀ * ψ₁)) = ord ψ₀ + ord ψ₁ := by
  have h2 : (2 : V) ≠ 0 := two_ne_zero
  refine ⟨?_, ?_, ?_⟩
  · rw [ord_mul h2 (pow_ne_zero 2 h₀), ord_two, sq, ord_mul h₀ h₀]; ring
  · rw [ord_mul h2 (pow_ne_zero 2 h₁), ord_two, sq, ord_mul h₁ h₁]; ring
  · rw [ord_mul h2 (mul_ne_zero h₀ h₁), ord_two, ord_mul h₀ h₁]; ring

theorem ord_ε_zpow (n : ℤ) : ord (ε ^ n) = n := by
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · rw [zpow_natCast, ord_ε_pow]
  · rw [zpow_neg, zpow_natCast, ord_inv' (pow_ne_zero k ε_ne_zero), ord_ε_pow]

/-- A term `c·εⁿ` with an integer `c ≠ 0` has order `n`. -/
theorem ord_term {c : ℤ} (hc : c ≠ 0) (n : ℤ) : ord (RatFunc.C (c : ℚ) * ε ^ n) = n := by
  have hC : RatFunc.C (c : ℚ) ≠ 0 := by simpa using hc
  rw [ord_mul hC (zpow_ne_zero n ε_ne_zero), ord_ε_zpow, ord, RatFunc.intDegree_C]; ring

/-! ## Full spinors, by leading terms -/

/-- A leading term `c·εⁿ`, kept as the pair `(c, n)`. -/
@[ext]
structure Term where
  c : GaussianInt
  n : ℤ
  deriving DecidableEq

def Term.mul (a b : Term) : Term := ⟨a.c * b.c, a.n + b.n⟩

/-- A spinor read by its leading terms. -/
abbrev TSpinor := Term × Term

/-- The order of the direction. -/
def tdirOrd (ψ : TSpinor) : ℤ := ψ.1.n - ψ.2.n

/-- The standard direction a spinor is infinitesimally close to. -/
def shadow (ψ : TSpinor) : GaussianInt × GaussianInt :=
  if ψ.2.n < ψ.1.n then (0, 1) else if ψ.1.n < ψ.2.n then (1, 0) else (ψ.1.c, ψ.2.c)

def scale (s : Term) (ψ : TSpinor) : TSpinor := (s.mul ψ.1, s.mul ψ.2)

theorem tdirOrd_scale (s : Term) (ψ : TSpinor) : tdirOrd (scale s ψ) = tdirOrd ψ := by
  simp only [tdirOrd, scale, Term.mul]; ring

/-- **Scaling by any term, of any order, does not move the shadow.** -/
theorem shadow_scale (s : Term) (ψ : TSpinor) : samePoint (shadow (scale s ψ)) (shadow ψ) := by
  rcases lt_trichotomy ψ.1.n ψ.2.n with h | h | h
  · have h1 : ¬ψ.2.n < ψ.1.n := by omega
    simp [shadow, scale, Term.mul, samePoint, h, h1]
  · simp [shadow, scale, Term.mul, samePoint, h]; ring
  · simp [shadow, scale, Term.mul, samePoint, h]

/-- A finite tessarine acting on a spinor of terms: it multiplies the coefficients, not the orders. -/
def tact (x : Tess) (ψ : TSpinor) : TSpinor := (⟨plus x * ψ.1.c, ψ.1.n⟩, ⟨minus x * ψ.2.c, ψ.2.n⟩)

/-- **Finite tessarines commute with taking shadows**: they fix both poles and move a finite shadow as
they move the direction. -/
theorem shadow_act (x : Tess) (ψ : TSpinor) : samePoint (shadow (tact x ψ)) (act x (shadow ψ)) := by
  rcases lt_trichotomy ψ.1.n ψ.2.n with h | h | h
  · have h1 : ¬ψ.2.n < ψ.1.n := by omega
    simp [shadow, tact, act, samePoint, h, h1]
  · simp [shadow, tact, act, samePoint, h]; ring
  · simp [shadow, tact, act, samePoint, h]

/-- `diag(a, b)` with term entries. -/
def tdiag (a b : Term) (ψ : TSpinor) : TSpinor := (a.mul ψ.1, b.mul ψ.2)

/-- It shifts the direction's order by `ord a − ord b`. -/
theorem dirOrd_tdiag (a b : Term) (ψ : TSpinor) : tdirOrd (tdiag a b ψ) = tdirOrd ψ + (a.n - b.n) := by
  simp only [tdirOrd, tdiag, Term.mul]; ring

/-- The boost with Doppler factor `ω`: `diag(ω, 1)`. -/
def boostω : TSpinor → TSpinor := tdiag ⟨1, -1⟩ ⟨1, 0⟩

/-- **The headlight effect**: the boost with Doppler factor `ω` sends every direction that is not near `0`
to the pole `∞`. Directions near `0` at order `d ≥ 1` move up one order, toward the finite ones. -/
theorem headlight (ψ : TSpinor) :
    (tdirOrd ψ ≤ 0 → shadow (boostω ψ) = (1, 0)) ∧ tdirOrd (boostω ψ) = tdirOrd ψ - 1 := by
  refine ⟨fun h => ?_, by rw [boostω, dirOrd_tdiag]; ring⟩
  simp only [tdirOrd] at h
  have e : boostω ψ = (⟨ψ.1.c, ψ.1.n - 1⟩, ⟨ψ.2.c, ψ.2.n⟩) :=
    Prod.ext (Term.ext (by simp [boostω, tdiag, Term.mul]) (by simp [boostω, tdiag, Term.mul]; ring))
      (Term.ext (by simp [boostω, tdiag, Term.mul]) (by simp [boostω, tdiag, Term.mul]))
  rw [e, shadow, if_neg (by dsimp only; omega), if_pos (by dsimp only; omega)]

end AlgebraicPhysics.Orders
