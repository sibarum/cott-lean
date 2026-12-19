import AlgebraicPhysics.Spacetime
import AlgebraicPhysics.SpinSign
import AlgebraicPhysics.Lattice12

/-!
# Particles on the tessarines: the algebra the sketch relies on

`docs/particles.md` sketches a model in which particles carry tessarine labels, positions and velocities, the field
at a particle is computed from the others as `Σ c · (x − x_q)⁻¹`, and a particle turns its velocity by a Cayley
transform. This file proves the algebra that sketch reads off, over the Gaussian integers, with every quotient kept
as a pair.

* `mul_conjJ`, `tnorm_conjJ`, `tnorm_mul`: `x · conjJ x` is the norm `N(x) = x₊ x₋`, so `x⁻¹` is the pair
  `(conjJ x, N x)`, and it fails only at the zero divisors.
* `real_norm`: on the real slice `t + s·j` the norm is `t² − s²`, the 1+1 interval. Its zero divisors are the light
  cone.
* `coupling_parts`: for a label `c_i·i + c_j·j`, the scalar part of `c · F` is `−c_i F_i + c_j F_j` and its `k` part
  `c_i F_j + c_j F_i`.
* `cayley_balanced_iff`: `N(m + a) = N(m − a)`, for `m ≠ 0`, exactly when `a` has no `1` or `i` part.
* `turn_keeps_norm`: so turning a velocity by `(m + a)/(m − a)`, kept as the product with `conjJ (m − a)` over
  `N(m − a)²`, leaves its norm as it was.
* `cayley_boost`: `(2 + j)/(2 − j)` is `(5 + 4j)/3`, a boost to velocity `4/5`.
-/

namespace AlgebraicPhysics.Particles

open Motion Spinor Spacetime

/-- The norm `N(x) = x₊ · x₋`. -/
def tnorm (x : Tess) : GaussianInt := plus x * minus x

theorem tnorm_mul (x y : Tess) : tnorm (Tess.mul x y) = tnorm x * tnorm y := by
  simp only [tnorm, plus_mul, minus_mul]; ring

theorem tnorm_conjJ (x : Tess) : tnorm (conjJ x) = tnorm x := by
  simp only [tnorm, plus, minus, conjJ]; ring

/-- `x · conjJ x = N(x)`: the inverse is `conjJ x` over `N x`. -/
theorem mul_conjJ (x : Tess) : Tess.mul x (conjJ x) = ⟨tnorm x, 0⟩ := by
  refine Tess.ext ?_ ?_ <;> simp only [Tess.mul, conjJ, tnorm, plus, minus] <;> ring

/-- On the real slice `t + s·j` the norm is the interval `t² − s²`. -/
theorem real_norm (t s : ℤ) : tnorm ⟨(t : GaussianInt), (s : GaussianInt)⟩ = ((t ^ 2 - s ^ 2 : ℤ) : GaussianInt) := by
  simp only [tnorm, plus, minus]; push_cast; ring

/-- A label coupling `i` with `j`: `c_i·i + c_j·j`. -/
def label (ci cj : ℤ) : Tess := ⟨(ci : GaussianInt) * gi, (cj : GaussianInt)⟩

/-- The parts of `c · F`: scalar `−c_i F_i + c_j F_j` (the signature), and `k` `c_i F_j + c_j F_i` (the cross term).
`F = F₁ + F_i i + F_j j + F_k k` has `F.u = F₁ + F_i i` and `F.v = F_j + F_k i`. -/
theorem coupling_parts (ci cj : ℤ) (F : Tess) :
    (Tess.mul (label ci cj) F).u.re = -ci * F.u.im + cj * F.v.re ∧
      (Tess.mul (label ci cj) F).v.im = ci * F.v.re + cj * F.u.im := by
  simp only [Tess.mul, label, gi]
  constructor <;> simp [Zsqrtd.re_add, Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.im_add, Zsqrtd.re_intCast,
    Zsqrtd.im_intCast]

/-- `m + a`. -/
def shift (m : GaussianInt) (a : Tess) : Tess := ⟨m + a.u, a.v⟩

/-- `m − a`. -/
def unshift (m : GaussianInt) (a : Tess) : Tess := ⟨m - a.u, -a.v⟩

/-- The Cayley transform keeps the norm exactly when `a` is pure: no `1` and no `i` part. -/
theorem cayley_balanced_iff (m : GaussianInt) (hm : m ≠ 0) (a : Tess) :
    tnorm (shift m a) = tnorm (unshift m a) ↔ a.u = 0 := by
  have key : tnorm (shift m a) - tnorm (unshift m a) = 4 * m * a.u := by
    simp only [tnorm, plus, minus, shift, unshift]; ring
  constructor
  · intro h
    have h4 : (4 : GaussianInt) * m * a.u = 0 := by rw [← key, h, sub_self]
    rcases mul_eq_zero.mp h4 with h' | h'
    · rcases mul_eq_zero.mp h' with h'' | h''
      · exact absurd h'' (by decide)
      · exact absurd h'' hm
    · exact h'
  · intro h
    have : tnorm (shift m a) - tnorm (unshift m a) = 0 := by rw [key, h, mul_zero]
    exact sub_eq_zero.mp this

/-- Turning `w` by `(m + a)/(m − a)` with `a` pure, kept as `w · (m + a) · conjJ (m − a)` over `N(m − a)²`, leaves
its norm as it was. -/
theorem turn_keeps_norm (w a : Tess) (m : GaussianInt) (ha : a.u = 0) :
    tnorm (Tess.mul (Tess.mul w (shift m a)) (conjJ (unshift m a))) = tnorm w * tnorm (unshift m a) ^ 2 := by
  have hb : tnorm (shift m a) = tnorm (unshift m a) := by
    simp only [tnorm, plus, minus, shift, unshift, ha]; ring
  rw [tnorm_mul, tnorm_mul, tnorm_conjJ, hb]; ring

/-- `(2 + j)/(2 − j) = (5 + 4j)/3`: `(2 + j)·conjJ(2 − j) = (2 + j)² = 5 + 4j` over `N(2 − j) = 3`. A boost to
velocity `4/5`. -/
theorem cayley_boost :
    Tess.mul (shift 2 Tess.j) (conjJ (unshift 2 Tess.j)) = ⟨5, 4⟩ ∧ tnorm (unshift 2 Tess.j) = 3 := by
  decide


/-! ## 3+1: the label is energy-momentum

A particle's label is a Hermitian matrix, its energy-momentum. A photon is one spinor, `ψψ†`; a massive particle is
two, `ψψ† + χχ†` (`momentum`), and its mass is the coupling of the two.

* `mass_eq_coupling`: `det (ψψ† + χχ†) = c · c̄` with `c = det [ψ χ]`.
* `massless_iff`: the label is massless exactly when the halves are parallel, `c = 0`.
* `two_photons_mass`: two massless spinors, `(1, 0)` and `(0, 1)`, make a label of mass 1.
* `two_photon_mass`: in general `2 det (ψψ† + χχ†) = T₁T₂ − X₁X₂ − Y₁Y₂ − Z₁Z₂`, the product of the two light rays,
  `E₁E₂(1 − cos θ)`; `two_photon_mass_range`: it lies between 0 and `2T₁T₂`.
* `momentum_transform`: the two-spinor label transforms as an event, `A·P·A†`.
* `phase_invisible`: a phase `u` with `u·ū = 1` leaves `ψψ†` unchanged: the label forgets the type.
-/

open Matrix

/-! ### Over any commutative ring with conjugation

The label needs only a commutative ring with a conjugation: the Gaussian integers here, `ℤ[ζ₁₂]` below. Each lemma
is proved once for every such ring `R`, and the Gaussian ones are its instances.
-/

section General

variable {R : Type*} [CommRing R] [StarRing R]

/-- `ψψ†` over `R`. -/
def nullR (ψ : Fin 2 → R) : Matrix (Fin 2) (Fin 2) R :=
  !![ψ 0 * star (ψ 0), ψ 0 * star (ψ 1); ψ 1 * star (ψ 0), ψ 1 * star (ψ 1)]

/-- `ψψ† + χχ†` over `R`. -/
def momentumR (ψ χ : Fin 2 → R) : Matrix (Fin 2) (Fin 2) R := nullR ψ + nullR χ

/-- `det [ψ χ]` over `R`. -/
def couplingR (ψ χ : Fin 2 → R) : R := ψ 0 * χ 1 - ψ 1 * χ 0

theorem nullR_det (ψ : Fin 2 → R) : (nullR ψ).det = 0 := by
  rw [Matrix.det_fin_two]
  simp only [nullR, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one]
  ring

/-- Mass is the coupling of the halves, over any `R`. -/
theorem mass_eq_couplingR (ψ χ : Fin 2 → R) :
    (momentumR ψ χ).det = couplingR ψ χ * star (couplingR ψ χ) := by
  rw [Matrix.det_fin_two]
  simp only [momentumR, nullR, couplingR, Matrix.add_apply, of_apply, cons_val', cons_val_zero, cons_val_one,
    empty_val', cons_val_fin_one, star_sub, star_mul']
  ring

/-- Massless exactly when the halves are parallel, over any `R` without zero divisors. -/
theorem massless_iffR [NoZeroDivisors R] (ψ χ : Fin 2 → R) :
    (momentumR ψ χ).det = 0 ↔ couplingR ψ χ = 0 := by
  rw [mass_eq_couplingR, mul_eq_zero, star_eq_zero, or_self]

/-- A spinor's light ray transforms as an event, over any `R`. -/
theorem nullR_mulVec (A : Matrix (Fin 2) (Fin 2) R) (ψ : Fin 2 → R) : nullR (A *ᵥ ψ) = A * nullR ψ * Aᴴ := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;>
    simp [nullR, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.conjTranspose_apply, star_add, star_mul'] <;> ring

theorem momentumR_transform (A : Matrix (Fin 2) (Fin 2) R) (ψ χ : Fin 2 → R) :
    momentumR (A *ᵥ ψ) (A *ᵥ χ) = A * momentumR ψ χ * Aᴴ := by
  rw [momentumR, momentumR, nullR_mulVec, nullR_mulVec, Matrix.mul_add, Matrix.add_mul]

/-- A phase `u` with `u·ū = 1` leaves `ψψ†` unchanged, over any `R`. -/
theorem phase_invisibleR (u : R) (hu : u * star u = 1) (ψ : Fin 2 → R) :
    nullR (fun a => u * ψ a) = nullR ψ := by
  have key : ∀ x y : R, u * x * star (u * y) = x * star y := by
    intro x y; rw [star_mul']; linear_combination (x * star y) * hu
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;> exact key _ _

end General

/-- The Gaussian light ray is the general one. -/
theorem null_eq_nullR (ψ : Fin 2 → GaussianInt) : null ψ = nullR ψ := rfl

/-- The label of a particle with spinor halves `ψ`, `χ`: `ψψ† + χχ†`. -/
def momentum (ψ χ : Fin 2 → GaussianInt) : TwoAxes.M2 := null ψ + null χ

/-- The coupling of the halves: `det [ψ χ]`. -/
def coupling (ψ χ : Fin 2 → GaussianInt) : GaussianInt := ψ 0 * χ 1 - ψ 1 * χ 0

/-- **Mass is the coupling of the halves**: `det (ψψ† + χχ†) = c · c̄`. -/
theorem mass_eq_coupling (ψ χ : Fin 2 → GaussianInt) :
    (momentum ψ χ).det = coupling ψ χ * star (coupling ψ χ) :=
  mass_eq_couplingR ψ χ

/-- Massless exactly when the halves are parallel. -/
theorem massless_iff (ψ χ : Fin 2 → GaussianInt) : (momentum ψ χ).det = 0 ↔ coupling ψ χ = 0 := by
  rw [mass_eq_coupling]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · exact h
    · exact star_eq_zero.mp h
  · intro h; rw [h, zero_mul]

/-- Two photons make mass. -/
theorem two_photons_mass :
    (null ![1, 0]).det = 0 ∧ (null ![0, 1]).det = 0 ∧ (momentum ![1, 0] ![0, 1]).det = 1 := by
  refine ⟨null_det _, null_det _, ?_⟩
  rw [mass_eq_coupling]
  decide

/-- Twice the Minkowski product of two light rays in `lightRay`'s coordinates: `T₁T₂ − X₁X₂ − Y₁Y₂ − Z₁Z₂`. -/
def rayDot (a b : ℤ × ℤ × ℤ × ℤ) : ℤ := a.1 * b.1 - a.2.1 * b.2.1 - a.2.2.1 * b.2.2.1 - a.2.2.2 * b.2.2.2

/-- **The mass of two photons** is the product of their light rays: `2 det (ψψ† + χχ†) = T₁T₂ − X₁X₂ − Y₁Y₂ −
Z₁Z₂`, which reads `E₁E₂(1 − cos θ)`. -/
theorem two_photon_mass (ψ χ : Fin 2 → GaussianInt) :
    2 * (momentum ψ χ).det = ((rayDot (lightRay ψ) (lightRay χ) : ℤ) : GaussianInt) := by
  rw [Matrix.det_fin_two]
  refine Zsqrtd.ext ?_ ?_ <;>
    simp [momentum, null, rayDot, lightRay, nrm, wre, wim, pow_two, Zsqrtd.re_mul, Zsqrtd.im_mul,
      Zsqrtd.re_intCast, Zsqrtd.im_intCast] <;> ring

/-- Two light rays: `|X₁X₂ + Y₁Y₂ + Z₁Z₂| ≤ T₁T₂`, from `(T₁T₂)² − (v₁·v₂)² = |v₁ × v₂|²`. -/
theorem null_dot_bound (T₁ X₁ Y₁ Z₁ T₂ X₂ Y₂ Z₂ : ℤ) (h₁ : T₁ ^ 2 = X₁ ^ 2 + Y₁ ^ 2 + Z₁ ^ 2)
    (h₂ : T₂ ^ 2 = X₂ ^ 2 + Y₂ ^ 2 + Z₂ ^ 2) (hT : 0 ≤ T₁ * T₂) :
    -(T₁ * T₂) ≤ X₁ * X₂ + Y₁ * Y₂ + Z₁ * Z₂ ∧ X₁ * X₂ + Y₁ * Y₂ + Z₁ * Z₂ ≤ T₁ * T₂ := by
  refine abs_le_of_sq_le_sq' ?_ hT
  have lagrange : (T₁ * T₂) ^ 2 - (X₁ * X₂ + Y₁ * Y₂ + Z₁ * Z₂) ^ 2 =
      (Y₁ * Z₂ - Z₁ * Y₂) ^ 2 + (Z₁ * X₂ - X₁ * Z₂) ^ 2 + (X₁ * Y₂ - Y₁ * X₂) ^ 2 := by
    rw [mul_pow, h₁, h₂]; ring
  nlinarith [sq_nonneg (Y₁ * Z₂ - Z₁ * Y₂), sq_nonneg (Z₁ * X₂ - X₁ * Z₂), sq_nonneg (X₁ * Y₂ - Y₁ * X₂)]

theorem lightRay_time_nonneg (ψ : Fin 2 → GaussianInt) : 0 ≤ (lightRay ψ).1 := by
  simp only [lightRay, nrm]; positivity

/-- **Two photons' mass lies between 0 and `2E₁E₂`**: `0 ≤ T₁T₂ − v₁·v₂ ≤ 2T₁T₂`, the range of `1 − cos θ`. It is
0 exactly when the photons are parallel (`massless_iff`), and `2T₁T₂` when back to back. -/
theorem two_photon_mass_range (ψ χ : Fin 2 → GaussianInt) :
    0 ≤ rayDot (lightRay ψ) (lightRay χ) ∧
      rayDot (lightRay ψ) (lightRay χ) ≤ 2 * ((lightRay ψ).1 * (lightRay χ).1) := by
  have h := null_dot_bound _ _ _ _ _ _ _ _ (lightRay_null ψ) (lightRay_null χ)
    (mul_nonneg (lightRay_time_nonneg ψ) (lightRay_time_nonneg χ))
  simp only [rayDot]
  constructor <;> linarith [h.1, h.2]

/-- Back to back: `(1, 0)` and `(0, 1)` are the rays `(1, 0, 0, 1)` and `(1, 0, 0, −1)`, whose product is `2T₁T₂`. -/
theorem back_to_back :
    lightRay ![1, 0] = (1, 0, 0, 1) ∧ lightRay ![0, 1] = (1, 0, 0, -1) ∧
      rayDot (lightRay ![1, 0]) (lightRay ![0, 1]) = 2 := by
  decide

/-- The two-spinor label transforms as an event. -/
theorem momentum_transform (A : TwoAxes.M2) (ψ χ : Fin 2 → GaussianInt) :
    momentum (A *ᵥ ψ) (A *ᵥ χ) = A * momentum ψ χ * Aᴴ := by
  rw [momentum, momentum, null_mulVec, null_mulVec, Matrix.mul_add, Matrix.add_mul]

/-- **The label forgets the type**: a phase `u` with `u·ū = 1` leaves `ψψ†` unchanged. -/
theorem phase_invisible (u : GaussianInt) (hu : u * star u = 1) (ψ : Fin 2 → GaussianInt) :
    null (fun a => u * ψ a) = null ψ :=
  phase_invisibleR u hu ψ

/-- The interference of two spinors: `ψχ† + χψ†`. -/
def cross (ψ χ : Fin 2 → GaussianInt) : TwoAxes.M2 :=
  !![ψ 0 * star (χ 0) + χ 0 * star (ψ 0), ψ 0 * star (χ 1) + χ 0 * star (ψ 1);
    ψ 1 * star (χ 0) + χ 1 * star (ψ 0), ψ 1 * star (χ 1) + χ 1 * star (ψ 1)]

/-- **Photons on one site interfere**: they add as spinors, not as labels, and the label of the sum carries the
cross term `ψχ† + χψ†` beside the two labels. -/
theorem photons_interfere (ψ χ : Fin 2 → GaussianInt) :
    null (fun a => ψ a + χ a) = null ψ + null χ + cross ψ χ := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;> simp [null, cross] <;> ring

/-- **The cross term is never a particle**: `det (ψχ† + χψ†) = −c·c̄` with `c = det[ψ χ]`, so the part two
sources share is spacelike or null, never a massive future label. Its energy can take either sign. -/
theorem cross_det (ψ χ : Fin 2 → GaussianInt) :
    (cross ψ χ).det = -(coupling ψ χ * star (coupling ψ χ)) := by
  rw [Matrix.det_fin_two]
  simp only [cross, coupling, of_apply, cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one,
    star_sub, star_mul']
  ring

/-- **A shared part can carry negative energy**: opposite spinors share `−2·ψψ†`, a past light ray. -/
theorem cross_opposite (ψ : Fin 2 → GaussianInt) :
    cross ψ (fun a => -ψ a) = -((2 : GaussianInt) • null ψ) := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;> simp [null, cross] <;> ring

/-- **Interference sees the phase each label forgets**: turning one photon's phase by `−1`, which leaves its own
label unchanged (`phase_invisible`), reverses the cross term. -/
theorem interference_sees_phase (ψ χ : Fin 2 → GaussianInt) :
    null (fun a => ψ a + -1 * χ a) = null ψ + null χ - cross ψ χ ∧
      null (fun a => -1 * χ a) = null χ := by
  refine ⟨?_, phase_invisible (-1) (by decide) χ⟩
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;> simp [null, cross] <;> ring

/-! ### The label over ℤ[ζ₁₂]

Over the Gaussian integers `phase_invisible` covers four phases, `1, i, −1, −i`. Over `ℤ[ζ₁₂]` (`Lattice12.lean`'s
`Z12`, `a + b·ω` with Gaussian `a`, `b`) a spinor has twelve phases `ζ^q`, and the label forgets every one of them.

* `zeta_unit`: `ζ·ζ̄ = 1`, so `phase_invisible12`: every `ζ^q` leaves `ψψ†` unchanged.
* `zeta_not_gaussian`: `ζ` is not a Gaussian integer, so these phases are new: the Gaussian ones are `ζ^(3k)`.
* `mass_eq_coupling12`, `momentum_transform12`: mass is the coupling and the label transforms as an event, over
  `ℤ[ζ₁₂]` too (instances of the general lemmas); `massless_iff12`: massless exactly when the halves are parallel,
  since `ℤ[ζ₁₂]` has no zero divisors.
* `null_gauss`: a Gaussian spinor's light ray is the same over `ℤ[ζ₁₂]`, so the Gaussian labels sit inside.
-/

section Z12

open Charge12

/-- `ζ` has norm 1. -/
theorem zeta_unit : zeta * star zeta = 1 := by decide

/-- **The label forgets all twelve phases.** -/
theorem phase_invisible12 (q : ℕ) (ψ : Fin 2 → Z12) : nullR (fun a => zeta ^ q * ψ a) = nullR ψ :=
  phase_invisibleR _ (by rw [star_pow, ← mul_pow, zeta_unit, one_pow]) ψ

/-- `ζ` is not Gaussian. -/
theorem zeta_not_gaussian (c : GaussianInt) : gauss c ≠ zeta := by
  intro h
  have hb := congrArg Z12.b h
  simp only [gauss, zeta] at hb
  exact absurd hb (by decide)

theorem mass_eq_coupling12 (ψ χ : Fin 2 → Z12) :
    (momentumR ψ χ).det = couplingR ψ χ * star (couplingR ψ χ) :=
  mass_eq_couplingR ψ χ

theorem momentum_transform12 (A : Matrix (Fin 2) (Fin 2) Z12) (ψ χ : Fin 2 → Z12) :
    momentumR (A *ᵥ ψ) (A *ᵥ χ) = A * momentumR ψ χ * Aᴴ :=
  momentumR_transform A ψ χ

/-- Massless exactly when the halves are parallel, over `ℤ[ζ₁₂]` too: it has no zero divisors
(`Lattice12.gnorm_eq_zero`). -/
theorem massless_iff12 (ψ χ : Fin 2 → Z12) : (momentumR ψ χ).det = 0 ↔ couplingR ψ χ = 0 :=
  massless_iffR ψ χ

/-- A Gaussian spinor's light ray, read in `ℤ[ζ₁₂]`. -/
theorem null_gauss (ψ : Fin 2 → GaussianInt) : nullR (fun a => gauss (ψ a)) = (null ψ).map gauss := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;> simp [nullR, null, Lattice12.star_gauss, gauss_mul]

end Z12


/-! ## The field acts by a Lorentz transformation

The field at a particle is a traceless 2×2 matrix `X`: in electromagnetism `(E + iB)·σ`, its Hermitian part a boost
and its anti-Hermitian part a rotation. One tick of it acts by the Cayley pair `((1 + X)², 1 + det X)`.

* `traceless_sq`: `X² = −det X` for traceless `X` (Cayley–Hamilton).
* `cayley_pair`: `(1 + X)(1 − X) = 1 + det X`, so `(1 − X)⁻¹` is `(1 + X)` over `1 + det X`, a pair.
* `det_one_add`: `det (1 + X) = 1 + det X`.
* `field_keeps_mass`: acting on a label by `A = (1 + X)²` multiplies its determinant by the square of the pair's
  denominator `|1 + det X|²` and by nothing else: divided out, the mass is kept exactly.
-/

section Cayley

variable {R : Type*} [CommRing R]

theorem traceless_sq (X : Matrix (Fin 2) (Fin 2) R) (h : X.trace = 0) : X * X = (-X.det) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  rw [Matrix.trace_fin_two] at h
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two] <;>
    first
    | linear_combination (X 0 0) * h
    | linear_combination (X 0 1) * h
    | linear_combination (X 1 0) * h
    | linear_combination (X 1 1) * h

theorem cayley_pair (X : Matrix (Fin 2) (Fin 2) R) (h : X.trace = 0) :
    (1 + X) * (1 - X) = (1 + X.det) • (1 : Matrix (Fin 2) (Fin 2) R) := by
  have hs := traceless_sq X h
  have e : (1 + X) * (1 - X) = 1 - X * X := by noncomm_ring
  rw [e, hs, add_smul, one_smul, neg_smul, sub_neg_eq_add]

theorem det_one_add (X : Matrix (Fin 2) (Fin 2) R) (h : X.trace = 0) : (1 + X).det = 1 + X.det := by
  rw [Matrix.trace_fin_two] at h
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  simp
  linear_combination h

end Cayley

/-- **The field keeps the mass.** -/
theorem field_keeps_mass (X P : TwoAxes.M2) (h : X.trace = 0) :
    ((1 + X) * (1 + X) * P * ((1 + X) * (1 + X))ᴴ).det =
      (1 + X.det) ^ 2 * star ((1 + X.det) ^ 2) * P.det := by
  rw [det_transform]; simp only [Matrix.det_mul, det_one_add X h, star_mul', star_pow]; ring


/-! ## The field of a source

A source with label `P` seen across a separation event `R` gives the matrix `R · adj P`. Its scalar part is the
Minkowski product `R·P`; its traceless part `T` is the bivector `R ∧ P`, the field's shape. Doubled to stay in the
ring, `tl2 M = 2M − tr M`.

* `drift_invariant`: moving the source along its own worldline, `R ↦ R + λP`, leaves `T` unchanged. So the field of
  a uniformly moving source needs no choice of retarded, advanced or simultaneous point.
* `det_tl2`: `det (tl2 M) = 4 det M − (tr M)²`, so `−det T` is `(R·P)² − det R · det P`, the squared distance in the
  source's rest frame, times its mass squared.
* `source_covariant`: under a Lorentz `A` with `det A = 1`, `T ↦ A·T·A⁻¹`, the way a field transforms.
* `coulomb`: a source at rest, `P = m`, gives `T` the spatial separation `(X, Y, Z)·σ` times `2m`: purely electric
  and radial.
* `cone_quadratic`, `cone_discriminant`: the source crosses the light cone where `det (R + λP) = 0`, and that
  quadratic's discriminant is `−det T`. The square root in the field's size is the one that locates the retarded and
  advanced points: drift invariance moved the retardation choice into the root.
* `null_root_free`: on the light cone, `det R = 0`, `−det T = (tr (R · adj P))²` is a square and the field is
  rational.
-/

section Source

variable {R : Type*} [CommRing R]

/-- Twice the traceless part: `2M − tr M`. -/
def tl2 (M : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R := (2 : R) • M - M.trace • 1

theorem tl2_add_scalar (M : Matrix (Fin 2) (Fin 2) R) (c : R) : tl2 (M + c • 1) = tl2 M := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;> simp [tl2, Matrix.trace_fin_two] <;> ring

theorem drift_invariant (Rm P : Matrix (Fin 2) (Fin 2) R) (l : R) :
    tl2 ((Rm + l • P) * P.adjugate) = tl2 (Rm * P.adjugate) := by
  rw [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_adjugate, smul_smul, tl2_add_scalar]

theorem det_tl2 (M : Matrix (Fin 2) (Fin 2) R) : (tl2 M).det = 4 * M.det - M.trace ^ 2 := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  simp [tl2, Matrix.trace_fin_two]
  ring

theorem tl2_conj (A M : Matrix (Fin 2) (Fin 2) R) (h : A.det = 1) :
    tl2 (A * M * A.adjugate) = A * tl2 M * A.adjugate := by
  have h1 : A * A.adjugate = 1 := by rw [Matrix.mul_adjugate, h, one_smul]
  have h2 : A.adjugate * A = 1 := by rw [Matrix.adjugate_mul, h, one_smul]
  have ht : (A * M * A.adjugate).trace = M.trace := by
    rw [Matrix.trace_mul_cycle, h2, Matrix.one_mul]
  simp only [tl2, ht, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, h1]

/-- The source's worldline crosses the light cone where `det (R + λP) = 0`, a quadratic in `λ` with middle
coefficient `tr (R · adj P)`, twice the Minkowski product. -/
theorem cone_quadratic (Rm P : Matrix (Fin 2) (Fin 2) R) (l : R) :
    (Rm + l • P).det = Rm.det + l * (Rm * P.adjugate).trace + l ^ 2 * P.det := by
  simp [Matrix.det_fin_two, Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- **The root is the retardation**: the discriminant of `cone_quadratic` is `−det T`. Finding where the source
crosses the light cone takes exactly the square root the field's size takes. -/
theorem cone_discriminant (Rm P : Matrix (Fin 2) (Fin 2) R) :
    (Rm * P.adjugate).trace ^ 2 - 4 * Rm.det * P.det = -(tl2 (Rm * P.adjugate)).det := by
  rw [det_tl2, Matrix.det_mul, Matrix.det_adjugate]
  simp
  ring

/-- **On the light cone the root is rational**: with `det R = 0`, `−det T = (tr (R · adj P))²`, so the field
`4q · det P · T / (−det T)^(3/2)` is `4q · det P · T / (± tr (R · adj P))³`, the sign telling retarded from
advanced. -/
theorem null_root_free (Rm P : Matrix (Fin 2) (Fin 2) R) (h : Rm.det = 0) :
    -(tl2 (Rm * P.adjugate)).det = (Rm * P.adjugate).trace ^ 2 := by
  rw [← cone_discriminant, h]; ring

end Source

/-- **The field transforms as a field.** -/
theorem source_covariant (A Rm P : TwoAxes.M2) (h : A.det = 1) :
    tl2 ((A * Rm * Aᴴ) * (A * P * Aᴴ).adjugate) = A * tl2 (Rm * P.adjugate) * A.adjugate := by
  have h3 : Aᴴ * A.adjugateᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, Matrix.adjugate_mul, h, one_smul, Matrix.conjTranspose_one]
  rw [← tl2_conj A _ h]
  congr 1
  rw [Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, ← Matrix.adjugate_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Aᴴ, h3, Matrix.one_mul]

/-- **A source at rest gives the Coulomb field's shape.** -/
theorem coulomb (T X Y Z m : ℤ) :
    tl2 (event T X Y Z * ((m : GaussianInt) • (1 : TwoAxes.M2)).adjugate) = (2 * m : GaussianInt) • event 0 X Y Z := by
  rw [Matrix.adjugate_smul, Matrix.adjugate_one]
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;>
    simp [tl2, event, Matrix.trace_fin_two] <;> ring


/-! ## Signs: the field's action is the Lorentz force

The separation `R` runs from the source to the particle. The field matrix is `(e + i·b)·σ` (`fieldOf`): its Hermitian
part is electric, its anti-Hermitian part magnetic. One tick acts on the spinors by `W = n + G`, a step `1 + X` kept as
a pair; the label goes to `W·P·W†`.

* `lorentz_force`: to first order the label moves by `X·P + P·X†`, which is `2(e·p)` in energy and `2(E·e + p × b)` in
  momentum: `q(E + v × B)` and `q E·v`, with the signs of the Lorentz force.
* `moving_source`: a source with label `(E, p)` seen across `R = (t, r)` has electric part `2(E·r − t·p)` and magnetic
  part `2(p × r)`; at `t = 0` that is `B = v × E`, Biot–Savart's sense.
* `electric_push`: exactly, a particle at rest in an electric step gains momentum `2mna·r` along the field. With the
  Coulomb shape (`coulomb`), `a` has the sign of `q_p·q_s`: like charges repel, unlike attract.
* `magnetic_turn`: exactly, a magnetic step along `z` turns `x + i·y` by `(n − i·a)²`: clockwise seen from `+z` for
  `n, a > 0`, as `q v × B` turns a positive charge.
* `parallel_currents`: two charges moving along `x`, one at `+y` from the other, push apart by `4y(E_p E_s − p_p p_s)`:
  the magnetic attraction takes the momentum product off the electric repulsion.
-/

/-- The field matrix `(e + i·b)·σ`: electric `e`, magnetic `b`. -/
def fieldOf (e₁ e₂ e₃ b₁ b₂ b₃ : ℤ) : TwoAxes.M2 := event 0 e₁ e₂ e₃ + gi • event 0 b₁ b₂ b₃

/-- **The field's first-order action is the Lorentz force**: energy changes by `2 e·p`, momentum by
`2(E·e + p × b)`. -/
theorem lorentz_force (e₁ e₂ e₃ b₁ b₂ b₃ E p₁ p₂ p₃ : ℤ) :
    fieldOf e₁ e₂ e₃ b₁ b₂ b₃ * event E p₁ p₂ p₃ + event E p₁ p₂ p₃ * (fieldOf e₁ e₂ e₃ b₁ b₂ b₃)ᴴ =
      event (2 * (e₁ * p₁ + e₂ * p₂ + e₃ * p₃))
        (2 * (E * e₁ + (p₂ * b₃ - p₃ * b₂)))
        (2 * (E * e₂ + (p₃ * b₁ - p₁ * b₃)))
        (2 * (E * e₃ + (p₁ * b₂ - p₂ * b₁))) := by
  refine Matrix.ext fun a c => ?_
  simp only [Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  fin_cases a <;> fin_cases c <;> simp [fieldOf, event] <;> refine Zsqrtd.ext ?_ ?_ <;> simp [gi] <;> ring

/-- **Electric and magnetic parts of a moving source**: `T = (2(E·r − t·p) + 2i(p × r))·σ`. -/
theorem moving_source (t x y z E p₁ p₂ p₃ : ℤ) :
    tl2 (event t x y z * (event E p₁ p₂ p₃).adjugate) =
      fieldOf (2 * (E * x - t * p₁)) (2 * (E * y - t * p₂)) (2 * (E * z - t * p₃))
        (2 * (p₂ * z - p₃ * y)) (2 * (p₃ * x - p₁ * z)) (2 * (p₁ * y - p₂ * x)) := by
  refine Matrix.ext fun a c => ?_
  fin_cases a <;> fin_cases c <;>
    simp [tl2, fieldOf, event, Matrix.adjugate_fin_two, Matrix.trace_fin_two] <;>
    refine Zsqrtd.ext ?_ ?_ <;> simp [gi] <;> ring

/-- **Like charges repel**: an electric step `n + a·(r·σ)` on a particle at rest gives it momentum `2mna·r`, along
the field, and only a positive energy factor otherwise. -/
theorem electric_push (n a m x y z : ℤ) :
    ((n : GaussianInt) • 1 + (a : GaussianInt) • event 0 x y z) * event m 0 0 0 *
        ((n : GaussianInt) • 1 + (a : GaussianInt) • event 0 x y z)ᴴ =
      event (m * (n ^ 2 + a ^ 2 * (x ^ 2 + y ^ 2 + z ^ 2))) (2 * m * n * a * x) (2 * m * n * a * y)
        (2 * m * n * a * z) := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [event, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;>
    refine Zsqrtd.ext ?_ ?_ <;> simp [gi, sq] <;> ring

/-- **The cyclotron sense**: a magnetic step `n + a·(iσ_z)` turns the momentum's `x + i·y` by `(n − i·a)²`, so
`x̂` goes to `(n² − a², −2na)`: clockwise seen from `+z` for `n, a > 0`. -/
theorem magnetic_turn (n a T x y z : ℤ) :
    ((n : GaussianInt) • 1 + (a : GaussianInt) • gi • event 0 0 0 1) * event T x y z *
        ((n : GaussianInt) • 1 + (a : GaussianInt) • gi • event 0 0 0 1)ᴴ =
      event ((n ^ 2 + a ^ 2) * T) ((n ^ 2 - a ^ 2) * x + 2 * n * a * y) ((n ^ 2 - a ^ 2) * y - 2 * n * a * x)
        ((n ^ 2 + a ^ 2) * z) := by
  refine Matrix.ext fun i j => ?_
  fin_cases i <;> fin_cases j <;>
    simp [event, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] <;>
    refine Zsqrtd.ext ?_ ?_ <;> simp [gi, sq] <;> ring

/-- **Parallel currents attract**: a source moving along `x` and a particle moving along `x` at `+y` from it. The
electric push `4y·E_p·E_s` is reduced by the magnetic pull `4y·p_p·p_s`. -/
theorem parallel_currents (Es vs Ep vp y : ℤ) :
    tl2 (event 0 0 y 0 * (event Es vs 0 0).adjugate) * event Ep vp 0 0 +
        event Ep vp 0 0 * (tl2 (event 0 0 y 0 * (event Es vs 0 0).adjugate))ᴴ =
      event 0 0 (4 * y * (Ep * Es - vp * vs)) 0 := by
  rw [moving_source, lorentz_force]
  congr 1 <;> ring


/-! ## A meeting is a mirror

§3 had a particle absorb a photon by adding `φφ†` to its label. That always raises the mass: a free electron cannot
absorb a photon (established), so on one fermion per site absorption by an elementary fermion is out.

* `det_add_two`: `det (P + K) = det P + det K + tr (adj P · K)`.
* `absorb_raises_mass`: for a massive future label and a nonzero future light ray, the mass strictly rises.

What a two-body meeting can do without a choice: with `Q = P + K` the total, the mirror `X ↦ Q·adj X·Q`, over the
pair's scale `det Q` (`mirror`). In the frame where `Q` is at rest it is the parity mirror `adj`, which reverses every
momentum (`mirror_rest`): backscatter.

* `mirror_sum`: the two mirrored labels sum to `Q`, over the scale: energy-momentum is conserved.
* `mirror_det`: each label's determinant is kept: the masses are kept, a photon stays a photon (`mirror_null`).
* `mirror_twice`: mirroring twice gives back the labels: the meeting is reversible.
* `compton_backscatter`: an electron at rest, mass `m`, and a photon of energy `k` along `z` leave the photon with
  energy `k·m/(m + 2k)` going back: Compton's formula at 180°, `k′ = k / (1 + (k/m)(1 − cos θ))`.
-/

section Mirror

variable {R : Type*} [CommRing R]

theorem det_add_two (P K : Matrix (Fin 2) (Fin 2) R) :
    (P + K).det = P.det + K.det + (P.adjugate * K).trace := by
  rw [Matrix.det_fin_two, Matrix.det_fin_two, Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.adjugate_fin_two]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem adjugate_add_two (P K : Matrix (Fin 2) (Fin 2) R) : (P + K).adjugate = P.adjugate + K.adjugate := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;> simp [Matrix.adjugate_fin_two] <;> ring

/-- The mirror through `Q`: `Q·adj X·Q`, a label over the scale `det Q`. -/
def mirror (Q X : Matrix (Fin 2) (Fin 2) R) : Matrix (Fin 2) (Fin 2) R := Q * X.adjugate * Q

/-- **Energy-momentum is conserved**: the mirrored labels sum to `Q`, over `det Q`. -/
theorem mirror_sum (P K : Matrix (Fin 2) (Fin 2) R) :
    mirror (P + K) P + mirror (P + K) K = (P + K).det • (P + K) := by
  rw [mirror, mirror, ← Matrix.add_mul, ← Matrix.mul_add, ← adjugate_add_two, Matrix.mul_adjugate, Matrix.smul_mul,
    Matrix.one_mul]

/-- **Masses are kept**: `det (Q·adj X·Q) = (det Q)² · det X`. -/
theorem mirror_det (Q X : Matrix (Fin 2) (Fin 2) R) : (mirror Q X).det = Q.det ^ 2 * X.det := by
  rw [mirror, Matrix.det_mul, Matrix.det_mul, Matrix.det_adjugate]
  simp; ring

theorem mirror_null (Q X : Matrix (Fin 2) (Fin 2) R) (h : X.det = 0) : (mirror Q X).det = 0 := by
  rw [mirror_det, h, mul_zero]

/-- **In the rest frame of `Q` the mirror is parity**: every momentum reverses. -/
theorem mirror_rest (M : R) (X : Matrix (Fin 2) (Fin 2) R) :
    mirror (M • (1 : Matrix (Fin 2) (Fin 2) R)) X = (M * M) • X.adjugate := by
  rw [mirror, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul]

/-- **The meeting is reversible**: mirroring twice gives back `X`, scaled by `(det Q)²`. -/
theorem mirror_twice (Q X : Matrix (Fin 2) (Fin 2) R) : mirror Q (mirror Q X) = Q.det ^ 2 • X := by
  have hadj : X.adjugate.adjugate = X := by
    refine Matrix.ext fun a b => ?_
    fin_cases a <;> fin_cases b <;> simp [Matrix.adjugate_fin_two]
  rw [mirror, mirror, Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, hadj]
  have h1 : Q * Q.adjugate = Q.det • 1 := Matrix.mul_adjugate Q
  have h2 : Q.adjugate * Q = Q.det • 1 := Matrix.adjugate_mul Q
  calc Q * (Q.adjugate * (X * Q.adjugate)) * Q = (Q * Q.adjugate) * X * (Q.adjugate * Q) := by
        simp only [Matrix.mul_assoc]
    _ = Q.det ^ 2 • X := by
        rw [h1, h2]; simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul, sq]

end Mirror

/-- **Absorbing a photon raises the mass.** For a massive future label `(E, p)` and a nonzero future light ray
`(T, k)`, `(E + T)² − |p + k|² > E² − |p|²`: the difference is `2(E·T − p·k)`, positive. -/
theorem absorb_raises_mass (E p₁ p₂ p₃ T x y z : ℤ) (hE : 0 ≤ E) (hm : p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 < E ^ 2)
    (hT : 0 < T) (hk : T ^ 2 = x ^ 2 + y ^ 2 + z ^ 2) :
    E ^ 2 - (p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2) < (E + T) ^ 2 - ((p₁ + x) ^ 2 + (p₂ + y) ^ 2 + (p₃ + z) ^ 2) := by
  have lag : (p₁ * x + p₂ * y + p₃ * z) ^ 2 ≤ (p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2) * (x ^ 2 + y ^ 2 + z ^ 2) := by
    nlinarith [sq_nonneg (p₁ * y - p₂ * x), sq_nonneg (p₂ * z - p₃ * y), sq_nonneg (p₁ * z - p₃ * x)]
  have hE' : 0 < E := by
    rcases hE.lt_or_eq with h | h
    · exact h
    · subst h; nlinarith [sq_nonneg p₁, sq_nonneg p₂, sq_nonneg p₃]
  have hT2 : 0 < T ^ 2 := by positivity
  have hlt : (p₁ * x + p₂ * y + p₃ * z) ^ 2 < (E * T) ^ 2 := by
    rw [← hk] at lag
    calc (p₁ * x + p₂ * y + p₃ * z) ^ 2 ≤ (p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2) * T ^ 2 := lag
      _ < E ^ 2 * T ^ 2 := by exact mul_lt_mul_of_pos_right hm hT2
      _ = (E * T) ^ 2 := by ring
  have hET : 0 < E * T := mul_pos hE' hT
  have hdot : p₁ * x + p₂ * y + p₃ * z < E * T := by
    by_contra hc
    replace hc := not_lt.mp hc
    nlinarith
  nlinarith

/-- **A free charge cannot emit a photon**: the reverse of `absorb_raises_mass`. If a fermion's label after
emitting is `(E, p)`, massive and future, and the photon `(T, k)` is nonzero, the label before was heavier, so an
elementary mass cannot be kept. Emission needs a meeting or a field to take up the difference. -/
theorem no_free_emission (E p₁ p₂ p₃ T x y z : ℤ) (hE : 0 ≤ E) (hm : p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 < E ^ 2)
    (hT : 0 < T) (hk : T ^ 2 = x ^ 2 + y ^ 2 + z ^ 2) :
    (E + T) ^ 2 - ((p₁ + x) ^ 2 + (p₂ + y) ^ 2 + (p₃ + z) ^ 2) ≠ E ^ 2 - (p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2) :=
  (absorb_raises_mass E p₁ p₂ p₃ T x y z hE hm hT hk).ne'

/-- **Compton at 180°**: an electron at rest (mass `m`) and a photon of energy `k` along `z`. The total has
`det Q = m(m + 2k)`, and the mirrored photon is `m²·(k, 0, 0, −k)` over it: energy `k·m/(m + 2k)`, going back. -/
theorem compton_backscatter (m k : ℤ) :
    mirror (event m 0 0 0 + event k 0 0 k) (event k 0 0 k) = ((m * m : ℤ) : GaussianInt) • event k 0 0 (-k) ∧
      (event m 0 0 0 + event k 0 0 k).det = ((m * (m + 2 * k) : ℤ) : GaussianInt) := by
  constructor
  · refine Matrix.ext fun a b => ?_
    simp only [mirror, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, Matrix.smul_apply]
    fin_cases a <;> fin_cases b <;> simp [event] <;> ring
  · simp [event, Matrix.det_fin_two]; ring


/-! ## A photon's direction height comes from its history

A photon's direction is `(X, Y, Z)/T`, a rational point on the sphere; its height is `T` after common factors.
Labels are pairs, kept over their scale, so a scalar on the spinor changes the scale and not the direction
(`null_scale`), and the integer size carries no energy by itself. Every exact step multiplies sizes, so the height
is set by what the photon has met.

* `null_scale`: `(sψ)(sψ)† = s s̄ · ψψ†`.
* `mirror_raises_height`: a photon along the `z` axis (height 1) mirrored off an electron with label `(5, 3, 0, 0)`
  leaves along `(15, 0, −8)/17`: height 17.
-/

theorem null_scale (s : GaussianInt) (ψ : Fin 2 → GaussianInt) :
    null (fun a => s * ψ a) = (s * star s) • null ψ := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;> simp [null] <;> ring

/-- **A meeting raises the direction's height**: `(1, 0, 0, 1)` off `(5, 3, 0, 0)` gives `2·(17, 15, 0, −8)`, a
direction of height 17 where the photon came in along an axis. -/
theorem mirror_raises_height :
    mirror (event 5 3 0 0 + event 1 0 0 1) (event 1 0 0 1) = (2 : GaussianInt) • event 17 15 0 (-8) := by
  refine Matrix.ext fun a b => ?_
  simp only [mirror, Matrix.mul_apply, Fin.sum_univ_two, Matrix.adjugate_fin_two, Matrix.smul_apply]
  fin_cases a <;> fin_cases b <;> simp [event] <;> ring


/-! ## Patterns of opposite charges

Probe 22: how a pattern takes up light. Opposite charges attract (`electric_push`), and when they meet they are
mirrored (`mirror_rest`: both momenta reverse in their centre-of-momentum frame), so a pair bounces against itself
with its centre fixed: an antiphase mode from the existing rules.

* `collinear_no_magnetic`: a source moving along the line to the particle has no magnetic part, so a pair moving
  along its own axis feels only the electric field.
* `neutral_no_net_push`: a uniform field pushes opposite charges at rest by opposite momenta: light drives only the
  relative motion, never the centre, which is what makes a mode optical.
* `composite_heavier`: in 1+1, two future labels of masses `m₁, m₂` sum to a label of mass at least `m₁ + m₂`. A
  pattern whose mass is the sum of its parts' labels is never lighter than its parts, so its binding energy cannot be
  negative from labels alone.
* `bare_mass_nonneg`, `field_within_mass`: the coupling's square is a nonnegative integer, so a measured mass that
  includes the field is at least the field's: no negative bare mass.
-/

/-- **Motion along the axis has no magnetic part**: a source with momentum `a·r` along the separation `r`. -/
theorem collinear_no_magnetic (t x y z E a : ℤ) :
    tl2 (event t x y z * (event E (a * x) (a * y) (a * z)).adjugate) =
      fieldOf (2 * (E - t * a) * x) (2 * (E - t * a) * y) (2 * (E - t * a) * z) 0 0 0 := by
  rw [moving_source]
  congr 1 <;> ring

/-- **A uniform field drives only the relative motion of a neutral pair**: at rest, charges whose scales satisfy
`c₁E₁ + c₂E₂ = 0` (opposite charges, `c = qΔt/4E`) get opposite first-order pushes. -/
theorem neutral_no_net_push (e₁ e₂ e₃ c₁ c₂ E₁ E₂ : ℤ) (h : c₁ * E₁ + c₂ * E₂ = 0) :
    (fieldOf (c₁ * e₁) (c₁ * e₂) (c₁ * e₃) 0 0 0 * event E₁ 0 0 0 +
        event E₁ 0 0 0 * (fieldOf (c₁ * e₁) (c₁ * e₂) (c₁ * e₃) 0 0 0)ᴴ) +
      (fieldOf (c₂ * e₁) (c₂ * e₂) (c₂ * e₃) 0 0 0 * event E₂ 0 0 0 +
        event E₂ 0 0 0 * (fieldOf (c₂ * e₁) (c₂ * e₂) (c₂ * e₃) 0 0 0)ᴴ) = 0 := by
  have hadd : ∀ a b c d a' b' c' d' : ℤ,
      event a b c d + event a' b' c' d' = event (a + a') (b + b') (c + c') (d + d') := by
    intro a b c d a' b' c' d'
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [event] <;> ring
  have h0 : event 0 0 0 0 = 0 := by
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [event]
  rw [lorentz_force, lorentz_force, hadd, ← h0]
  congr 1 <;>
    first | ring1 | linear_combination 2 * e₁ * h | linear_combination 2 * e₂ * h | linear_combination 2 * e₃ * h

/-- **A sum of labels is never lighter than its parts** (1+1, light-cone coordinates `a = E + p`, `b = E − p`):
with `a_i, b_i ≥ 0` and `a_i b_i = m_i²`, `(a₁ + a₂)(b₁ + b₂) ≥ (m₁ + m₂)²`. -/
theorem composite_heavier (a₁ b₁ a₂ b₂ m₁ m₂ : ℤ) (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂)
    (h₁ : a₁ * b₁ = m₁ ^ 2) (h₂ : a₂ * b₂ = m₂ ^ 2) :
    (m₁ + m₂) ^ 2 ≤ (a₁ + a₂) * (b₁ + b₂) := by
  have hsq : (2 * m₁ * m₂) ^ 2 ≤ (a₁ * b₂ + a₂ * b₁) ^ 2 := by
    nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁)]
  have hcross : 2 * m₁ * m₂ ≤ a₁ * b₂ + a₂ * b₁ := by
    have h0 : 0 ≤ a₁ * b₂ + a₂ * b₁ := by positivity
    by_contra hc
    nlinarith [mul_self_lt_mul_self h0 (not_le.mp hc)]
  nlinarith

/-- **No negative bare mass**: the coupling's square `c·c̄` is a nonnegative integer. A particle whose measured mass
includes its field cannot be lighter than that field: with `composite_heavier`, `m ≥ m_field`. -/
theorem bare_mass_nonneg (c : GaussianInt) : c * star c = ((c.norm : ℤ) : GaussianInt) ∧ 0 ≤ c.norm :=
  ⟨(Zsqrtd.norm_eq_mul_conj c).symm, Zsqrtd.norm_nonneg (by norm_num) c⟩

/-- **The field never outweighs the particle** (1+1): if the measured label is the coupling's label plus the field's,
masses `m₀` and `m_f`, then the measured mass squared is at least `m_f²`. -/
theorem field_within_mass (a₀ b₀ a_f b_f m₀ m_f : ℤ) (ha₀ : 0 ≤ a₀) (hb₀ : 0 ≤ b₀) (ha_f : 0 ≤ a_f)
    (hb_f : 0 ≤ b_f) (h₀ : a₀ * b₀ = m₀ ^ 2) (h_f : a_f * b_f = m_f ^ 2) :
    m_f ^ 2 ≤ (a₀ + a_f) * (b₀ + b_f) := by
  have := composite_heavier a₀ b₀ a_f b_f m₀ m_f ha₀ hb₀ ha_f hb_f h₀ h_f
  have := mul_nonneg ha₀ hb_f; have := mul_nonneg ha_f hb₀
  nlinarith

/-- **The field's strength is the coupling's**: the numerator `det P · T` of a source's field is `c·c̄ · T`, with
`c = det[ψ χ]` the coupling of its halves. -/
theorem field_from_coupling (Rm : TwoAxes.M2) (ψ χ : Fin 2 → GaussianInt) :
    (momentum ψ χ).det • tl2 (Rm * (momentum ψ χ).adjugate) =
      (coupling ψ χ * star (coupling ψ χ)) • tl2 (Rm * (momentum ψ χ).adjugate) := by
  rw [mass_eq_coupling]

/-- **A half alone has no Coulomb field**: a null source's numerator `det P · T` vanishes. A source moving at the
speed of light keeps only the field in the plane where `R·P = 0`: its velocity field flattens to a shock
(established). -/
theorem null_source_no_field (Rm : TwoAxes.M2) (ψ : Fin 2 → GaussianInt) :
    (null ψ).det • tl2 (Rm * (null ψ).adjugate) = 0 := by
  rw [null_eq_nullR, nullR_det, zero_smul]


/-! ## Electric charge from the type

The type phase is `3(B − L)`, one integer per field. Electric charge `Q = T₃ + Y` cannot be one: it differs between
the two members of a doublet. Adding one bit `s = ±1`, which member (up or down), is enough:

* `charge_from_type`: on every Dirac fermion of one generation, `u`, `d`, `ν`, `e`, the left half (a doublet member)
  and the right half (a singlet) have the same charge, and `6Q = 3(B − L) + 3s` on both.
* and, in the same check, so `6Q` is always even on fermions, and the charge's phase `ζ^(6Q) = ζ^(3(B − L)) · i^s` is an
  Eisenstein unit.

Doublet members have `6Q = 6Y + 3s`; singlets `6Q = 6Y`. The values are `SpinSign.lean`'s table.
-/

/-- The Dirac fermions as (left doublet, right singlet, bit `s`). -/
def diracFermions : List (String × String × ℤ) :=
  [("Q_L", "u_R", 1), ("Q_L", "d_R", -1), ("L_L", "ν_R", 1), ("L_L", "e_R", -1)]

/-- Both halves have `6Q = 3(B − L) + 3s`, the left as a doublet member (`6Y + 3s`), the right as a singlet (`6Y`),
and `6Q` is even. -/
def chargeCheck (x : String × String × ℤ) : Bool :=
  match smBL.find? (·.name = x.1), smBL.find? (·.name = x.2.1) with
  | some l, some r =>
    l.y6 + 3 * x.2.2 = r.y6 && r.y6 = r.bl3 + 3 * x.2.2 && l.bl3 = r.bl3 && (r.bl3 + 3 * x.2.2) % 2 = 0
  | _, _ => false

/-- **Electric charge is `3(B − L)` and one bit**, the same on both halves, and always even in sixths. -/
theorem charge_from_type : diracFermions.all chargeCheck = true := by decide


/-! ## The bit is a charge: `T`

`T = (3(B − L) − 6Y)/3` is the anomaly lattice's second generator (`Anomaly.lean`).

* `t_ternary`: on every field of the table, `3` divides `3(B − L) − 6Y` and `T ∈ {−1, 0, 1}`.
* `t_is_bit`: on every Dirac fermion, `T = 0` on the left half (a doublet) and `T = −s` on the right half (a
  singlet), so the bit of `charge_from_type` is the right half's `T`.
-/

/-- `T` of a field. -/
def tOf (f : FieldBL) : ℤ := (f.bl3 - f.y6) / 3

theorem t_ternary : smBL.all (fun f => (f.bl3 - f.y6) % 3 = 0 && -1 ≤ tOf f && tOf f ≤ 1) = true := by decide

/-- **The bit is the right half's `T`.** -/
theorem t_is_bit : diracFermions.all (fun x =>
    match smBL.find? (·.name = x.1), smBL.find? (·.name = x.2.1) with
    | some l, some r => tOf l = 0 && tOf r = -x.2.2
    | _, _ => false) = true := by
  decide

/-! ## The mass coupling keeps every charge

The coupling joins a left half to a right half through the Higgs. The left half is the right half plus the Higgs
the coupling carries: `H` for down-type (`s = −1`), its conjugate `H̄` for up-type (`s = 1`). With the bit, that is
right = left + `s · H`. These are the Yukawa terms `Q̄_L H d_R` and `Q̄_L H̃ u_R` read as a balance of charges.

* `mass_keeps_charge`: on every Dirac fermion, `6Y`, `T` and `3(B − L)` of the right half are the left half's plus
  `s` times the Higgs's, and the Higgs's down member (the one the coupling uses) has `6Q = 6Y − 3 = 0`. So electric
  charge passes through the coupling unchanged.
-/

/-- The right half is the left half plus `s · H`, in each of `6Y`, `T`, `3(B − L)`, and the Higgs's down member is
neutral. -/
def yukawaCheck (x : String × String × ℤ) : Bool :=
  match smBL.find? (·.name = x.1), smBL.find? (·.name = x.2.1), smBL.find? (·.name = "H") with
  | some l, some r, some h =>
    r.y6 = l.y6 + x.2.2 * h.y6 && tOf r = tOf l + x.2.2 * tOf h && r.bl3 = l.bl3 + x.2.2 * h.bl3 &&
      h.y6 - 3 = 0
  | _, _, _ => false

/-- **The mass coupling keeps every charge.** -/
theorem mass_keeps_charge : diracFermions.all yukawaCheck = true := by decide


/-! ## The internal clock: mixing the halves

The label `ψψ† + χχ†` does not fix its halves. Write them as the columns of one matrix `H = [ψ χ]` (`halves`): then
the label is `H·H†` and the coupling is `det H`. Mixing the halves by a matrix `W` from the right, `H ↦ H·W` (`mix`),
turns the label into `H·(W·W†)·H†`. So every `W` with `W·W† = s` (a unitary, kept as a pair with its scale `s`)
leaves the label as it was, up to that scale, and moves the halves. This is the freedom a free particle can turn in
every tick without its energy-momentum changing.

* `momentum_eq`, `coupling_eq`: the label is `H·H†`, the coupling is `det H`.
* `mix_keeps_label`: if `W·W† = s`, mixing multiplies the label by `s` and changes nothing else.
* `label_fixes_halves`: for a massive label the converse holds: if mixing keeps the label up to `s`, then
  `W·W† = s`. The halves are fixed by the label up to exactly the scaled unitaries, and that is the residual.
* `mix_coupling`: mixing multiplies the coupling by `det W`.
* `lorentz_commutes`: a Lorentz `A` acts from the left and the mixing from the right, so they commute: the mixing is
  internal.
* `tick_unitary`, `tick_det`: for a traceless anti-Hermitian `G` and an integer `n`, the tick `W = n + G` has
  `W·W† = n² + det G` and `det W = n² + det G`, a real scale: it moves the halves and keeps the coupling's phase.
* `axial_phase`: a common phase `u` on both halves scales each half's reading by the real `u·ū` and turns the coupling by
  `u²`: it moves the coupling's phase and no reading of a half. The next section shows it is the axial rotation.
* `one_half_moves`: the tick `2 + G` with `G = [0, −1; 1, 0]`, on the halves `(1, 0)`, `(0, 1)` of a particle at
  rest: the label is kept, `5·P`, and the first half's reading moves from `5·ψψ†` to another null matrix. The next
  section shows that such an off-diagonal mixing turns a particle toward its conjugate, so a charge forbids it
  (`charge_forbids_mixing`).
-/

/-- The halves as the columns of one matrix, `[ψ χ]`. -/
def halves (ψ χ : Fin 2 → GaussianInt) : TwoAxes.M2 := !![ψ 0, χ 0; ψ 1, χ 1]

/-- Mixing the halves by `W` from the right: the columns of `[ψ χ]·W`. -/
def mix (W : TwoAxes.M2) (ψ χ : Fin 2 → GaussianInt) : (Fin 2 → GaussianInt) × (Fin 2 → GaussianInt) :=
  (fun a => (halves ψ χ * W) a 0, fun a => (halves ψ χ * W) a 1)

theorem halves_mix (W : TwoAxes.M2) (ψ χ : Fin 2 → GaussianInt) :
    halves (mix W ψ χ).1 (mix W ψ χ).2 = halves ψ χ * W := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;> rfl

theorem momentum_eq (ψ χ : Fin 2 → GaussianInt) : momentum ψ χ = halves ψ χ * (halves ψ χ)ᴴ := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;>
    simp [momentum, null, halves, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]

theorem coupling_eq (ψ χ : Fin 2 → GaussianInt) : coupling ψ χ = (halves ψ χ).det := by
  rw [Matrix.det_fin_two]; simp [halves, coupling]; ring

theorem mix_momentum (W : TwoAxes.M2) (ψ χ : Fin 2 → GaussianInt) :
    momentum (mix W ψ χ).1 (mix W ψ χ).2 = halves ψ χ * (W * Wᴴ) * (halves ψ χ)ᴴ := by
  rw [momentum_eq, halves_mix, Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]

/-- **Mixing by a scaled unitary keeps the label.** -/
theorem mix_keeps_label (W : TwoAxes.M2) (s : GaussianInt) (h : W * Wᴴ = s • 1) (ψ χ : Fin 2 → GaussianInt) :
    momentum (mix W ψ χ).1 (mix W ψ χ).2 = s • momentum ψ χ := by
  rw [mix_momentum, h, momentum_eq, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

/-- **Mixing multiplies the coupling by `det W`.** -/
theorem mix_coupling (W : TwoAxes.M2) (ψ χ : Fin 2 → GaussianInt) :
    coupling (mix W ψ χ).1 (mix W ψ χ).2 = coupling ψ χ * W.det := by
  rw [coupling_eq, coupling_eq, halves_mix, Matrix.det_mul]

/-- **A massive label fixes its halves up to exactly the scaled unitaries.** -/
theorem label_fixes_halves (W : TwoAxes.M2) (s : GaussianInt) (ψ χ : Fin 2 → GaussianInt)
    (hc : coupling ψ χ ≠ 0) (h : momentum (mix W ψ χ).1 (mix W ψ χ).2 = s • momentum ψ χ) :
    W * Wᴴ = s • 1 := by
  set H := halves ψ χ
  have hH : H.det ≠ 0 := by rw [← coupling_eq]; exact hc
  have hd : H.det * star H.det ≠ 0 := mul_ne_zero hH (star_ne_zero.mpr hH)
  have key : ∀ M : TwoAxes.M2, H.adjugate * (H * M * Hᴴ) * (Hᴴ).adjugate = (H.det * star H.det) • M := by
    intro M
    have e : H.adjugate * (H * M * Hᴴ) * (Hᴴ).adjugate = (H.adjugate * H) * M * (Hᴴ * (Hᴴ).adjugate) := by
      simp only [Matrix.mul_assoc]
    rw [e, Matrix.adjugate_mul, Matrix.mul_adjugate, Matrix.det_conjTranspose, Matrix.smul_mul, Matrix.one_mul,
      Matrix.mul_smul, Matrix.mul_one, smul_smul, mul_comm (star H.det)]
  rw [mix_momentum, momentum_eq] at h
  have h2 : H * (W * Wᴴ) * Hᴴ = H * (s • 1) * Hᴴ := by
    rw [h, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
  have h3 := congrArg (fun M => H.adjugate * M * (Hᴴ).adjugate) h2
  simp only [key] at h3
  refine Matrix.ext fun i j => ?_
  have := congrFun (congrFun h3 i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at this
  exact mul_left_cancel₀ hd this

/-- A Lorentz `A` turns each half: `[Aψ Aχ] = A·[ψ χ]`. -/
theorem halves_mulVec (A : TwoAxes.M2) (ψ χ : Fin 2 → GaussianInt) :
    halves (A *ᵥ ψ) (A *ᵥ χ) = A * halves ψ χ := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;>
    simp [halves, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_two]

/-- **The mixing is internal**: it acts from the right, a Lorentz transformation from the left. -/
theorem lorentz_commutes (A W : TwoAxes.M2) (ψ χ : Fin 2 → GaussianInt) :
    halves (A *ᵥ ψ) (A *ᵥ χ) * W = A * (halves ψ χ * W) := by
  rw [halves_mulVec, Matrix.mul_assoc]

/-- **The tick is a scaled unitary**: `(n + G)(n + G)† = n² + det G` for traceless anti-Hermitian `G`. -/
theorem tick_unitary (n : ℤ) (G : TwoAxes.M2) (ha : Gᴴ = -G) (ht : G.trace = 0) :
    ((n : GaussianInt) • 1 + G) * ((n : GaussianInt) • 1 + G)ᴴ = ((n : GaussianInt) ^ 2 + G.det) • 1 := by
  set c : GaussianInt := (n : GaussianInt)
  have hc : star c = c := by simp [c]
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hc, ha]
  have e : (c • (1 : TwoAxes.M2) + G) * (c • 1 + -G) = (c * c) • 1 - G * G := by
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
      Matrix.mul_neg]
    abel
  rw [e, traceless_sq G ht, sub_eq_add_neg, ← neg_smul, neg_neg, ← add_smul, sq]

/-- The tick's determinant is the same real scale: it keeps the coupling's phase. -/
theorem tick_det (n : ℤ) (G : TwoAxes.M2) (ht : G.trace = 0) :
    ((n : GaussianInt) • 1 + G).det = (n : GaussianInt) ^ 2 + G.det := by
  rw [Matrix.trace_fin_two] at ht
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  simp
  linear_combination (n : GaussianInt) * ht

/-- **The axial phase**: a common phase scales each half's reading by `u·ū` and turns the coupling by `u²`. -/
theorem axial_phase (u : GaussianInt) (ψ χ : Fin 2 → GaussianInt) :
    null (u • ψ) = (u * star u) • null ψ ∧ coupling (u • ψ) (u • χ) = u ^ 2 * coupling ψ χ := by
  refine ⟨Matrix.ext fun a b => ?_, ?_⟩
  · fin_cases a <;> fin_cases b <;> simp [null, star_mul'] <;> ring
  · simp [coupling]; ring

/-- The tick `2 + G`, `G = [0, −1; 1, 0]`: a scaled unitary of scale 5. -/
def tick5 : TwoAxes.M2 := !![2, -1; 1, 2]

/-- **One half moves, the label does not.** On the halves `(1, 0)`, `(0, 1)` of a particle at rest, the tick keeps
the label (times 5) and the coupling (times 5), while the first half's reading leaves `5·ψψ†` for another null
matrix. -/
theorem one_half_moves :
    momentum (mix tick5 ![1, 0] ![0, 1]).1 (mix tick5 ![1, 0] ![0, 1]).2 = (5 : GaussianInt) • momentum ![1, 0] ![0, 1] ∧
    coupling (mix tick5 ![1, 0] ![0, 1]).1 (mix tick5 ![1, 0] ![0, 1]).2 = 5 * coupling ![1, 0] ![0, 1] ∧
    null (mix tick5 ![1, 0] ![0, 1]).1 ≠ (5 : GaussianInt) • null ![1, 0] ∧
    (null (mix tick5 ![1, 0] ![0, 1]).1).det = 0 := by
  have hu : tick5 * tick5ᴴ = (5 : GaussianInt) • 1 := by
    refine Matrix.ext fun a b => ?_
    fin_cases a <;> fin_cases b <;> decide
  refine ⟨mix_keeps_label _ _ hu _ _, ?_, ?_, null_det _⟩
  · rw [mix_coupling]; decide
  · intro h
    have := congrFun (congrFun h 0) 1
    revert this; decide


/-! ## Chirality: the second half is the right half, conjugated

In Dirac's theory the left half turns by `A` and the right half by `(A†)⁻¹`. The sketch turns both by `A`. The two
agree: the sketch's second half is the right half conjugated, `ε·ψ̄_R` (`conjSpinor`), which is the standard
two-component form of a Dirac fermion. Nothing is lost and no new structure is needed.

* `right_half`: `A·(ε v̄) = ε·(adj(A†)·v)`, and `right_law`: `adj(A†) = (A†)⁻¹` when `det A = 1`. So a right half
  turned by `(A†)⁻¹` is, conjugated, a sketch half turned by `A`.
* `null_conjSpinor`: the reading of a conjugated half is the parity mirror `adj` of the right half's own null
  matrix, the mirror of §3b.
* `dirac_right`, `dirac_left`: every two-spinor label satisfies the momentum-space Dirac equation, `P·ψ_R = c̄·ψ_L`
  and `adj P·ψ_L = c·ψ_R`, with `ψ_R = ε χ̄` and the coupling `c` as the mass. It is an identity, not a law imposed.
* `vector_phase`: a phase `u` on both of Dirac's halves is `(u, ū)` on the sketch's halves, and keeps the coupling.
  A common phase `(u, u)` on the sketch's halves is the axial rotation: it turns the coupling by `u²`.
* `charge_forbids_mixing`: a mixing that commutes with a charge phase `(u, ū)`, `u ≠ ū`, is diagonal. For a charged
  fermion the halves cannot mix: the off-diagonal part of a tick turns a particle toward its conjugate.
-/

/-- The conjugate spinor `ε·v̄ = (v̄₁, −v̄₀)`. -/
def conjSpinor (v : Fin 2 → GaussianInt) : Fin 2 → GaussianInt := ![star (v 1), -star (v 0)]

theorem conjSpinor_conjSpinor (v : Fin 2 → GaussianInt) : conjSpinor (conjSpinor v) = -v := by
  funext a; fin_cases a <;> simp [conjSpinor]

/-- **The right-handed law**: conjugating turns `adj(A†)` into `A`. -/
theorem right_half (A : TwoAxes.M2) (v : Fin 2 → GaussianInt) :
    A *ᵥ conjSpinor v = conjSpinor ((Aᴴ).adjugate *ᵥ v) := by
  funext a
  fin_cases a <;>
    simp [conjSpinor, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.adjugate_fin_two,
      Matrix.conjTranspose_apply, star_add, star_mul', star_neg] <;> ring

/-- `adj(A†)` is `(A†)⁻¹` for a Lorentz `A`. -/
theorem right_law (A : TwoAxes.M2) (h : A.det = 1) : (Aᴴ).adjugate * Aᴴ = 1 := by
  rw [Matrix.adjugate_mul, Matrix.det_conjTranspose, h, star_one, one_smul]

/-- **The conjugated half reads as the mirror** of the right half's null matrix. -/
theorem null_conjSpinor (v : Fin 2 → GaussianInt) : null (conjSpinor v) = (null v).adjugate := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;>
    simp [null, conjSpinor, Matrix.adjugate_fin_two, star_neg] <;> ring

/-- **The Dirac equation is an identity of the label**, right half: `P·ψ_R = c̄·ψ_L`. -/
theorem dirac_right (ψ χ : Fin 2 → GaussianInt) :
    momentum ψ χ *ᵥ conjSpinor χ = star (coupling ψ χ) • ψ := by
  funext a
  fin_cases a <;>
    simp [momentum, null, coupling, conjSpinor, Matrix.mulVec, dotProduct, Fin.sum_univ_two, star_sub,
      star_mul'] <;> ring

/-- **The Dirac equation is an identity of the label**, left half: `adj P·ψ_L = c·ψ_R`. -/
theorem dirac_left (ψ χ : Fin 2 → GaussianInt) :
    (momentum ψ χ).adjugate *ᵥ ψ = coupling ψ χ • conjSpinor χ := by
  funext a
  fin_cases a <;>
    simp [momentum, null, coupling, conjSpinor, Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two] <;> ring

/-- **A vector phase is `(u, ū)` on the sketch's halves**: it is `u` on the right half and keeps the coupling. -/
theorem vector_phase (u : GaussianInt) (hu : u * star u = 1) (ψ χ : Fin 2 → GaussianInt) :
    conjSpinor (star u • χ) = u • conjSpinor χ ∧ coupling (u • ψ) (star u • χ) = coupling ψ χ := by
  refine ⟨?_, ?_⟩
  · funext a; fin_cases a <;> simp [conjSpinor, star_mul']
  · simp only [coupling, Pi.smul_apply, smul_eq_mul]
    linear_combination (ψ 0 * χ 1 - ψ 1 * χ 0) * hu

/-- **A charge forbids mixing the halves**: a mixing that commutes with `(u, ū)`, `u ≠ ū`, is diagonal. -/
theorem charge_forbids_mixing (W : TwoAxes.M2) (u : GaussianInt) (hu : u ≠ star u)
    (h : W * Matrix.diagonal ![u, star u] = Matrix.diagonal ![u, star u] * W) : W 0 1 = 0 ∧ W 1 0 = 0 := by
  have h01 : W 0 1 * star u = u * W 0 1 := by
    simpa [Matrix.mul_diagonal, Matrix.diagonal_mul] using congrFun (congrFun h 0) 1
  have h10 : W 1 0 * u = star u * W 1 0 := by
    simpa [Matrix.mul_diagonal, Matrix.diagonal_mul] using congrFun (congrFun h 1) 0
  have hd : u - star u ≠ 0 := sub_ne_zero.mpr hu
  refine ⟨?_, ?_⟩
  · have e : (u - star u) * W 0 1 = 0 := by linear_combination (-1 : GaussianInt) * h01
    exact (mul_eq_zero.mp e).resolve_left hd
  · have e : (u - star u) * W 1 0 = 0 := by linear_combination h10
    exact (mul_eq_zero.mp e).resolve_left hd


/-! ## Spin is the difference of the halves

The label is the sum of the halves' null matrices, `P = ψψ† + χχ†`: the left current plus the right, Dirac's vector
current. Their difference `S = ψψ† − χχ†` (`spin`) is the axial current, Dirac's spin vector. Products are taken with
`mink X Y = tr X · tr Y − tr (X·Y)`, twice the Minkowski product (`mink_self`: `mink X X = 2 det X`).

* `spin_orthogonal`: `S·P = 0`. Spin is orthogonal to momentum.
* `spin_length`: `det S = −det P`. Spin is spacelike, as long as the mass.
* `spin_transform`: `S` turns by the same `A·S·A†` as `P`, and `mink_transform`: every product of two turned
  events is multiplied by `|det A|²`.
* `tick_unitary'`, `mink_time`: a tick `W = n + G` with `G` traceless anti-Hermitian (a magnetic step) keeps the
  time axis: each time component is multiplied by the real `s = n² + det G` (`det_real`).
* `field_keeps_spin_angle`: so every spatial dot product among the turned events is multiplied by `s²`. The angle
  between the spin's and the momentum's 3-vectors is kept exactly. Helicity constant in a magnetic field is `g = 2`.
-/

/-- The spin of a two-spinor particle: `ψψ† − χχ†`. -/
def spin (ψ χ : Fin 2 → GaussianInt) : TwoAxes.M2 := null ψ - null χ

/-- Twice the Minkowski product of two events. -/
def mink (X Y : TwoAxes.M2) : GaussianInt := X.trace * Y.trace - (X * Y).trace

theorem mink_eq_det (X Y : TwoAxes.M2) : mink X Y = (X + Y).det - X.det - Y.det := by
  simp [mink, Matrix.trace_fin_two, Matrix.det_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; ring

theorem mink_self (X : TwoAxes.M2) : mink X X = 2 * X.det := by
  rw [mink_eq_det, ← two_smul GaussianInt X, Matrix.det_smul]; simp; ring

/-- **Spin is orthogonal to momentum.** -/
theorem spin_orthogonal (ψ χ : Fin 2 → GaussianInt) : mink (spin ψ χ) (momentum ψ χ) = 0 := by
  simp [mink, spin, momentum, null, Matrix.trace_fin_two]; ring

/-- **Spin is as long as the mass**, and spacelike. -/
theorem spin_length (ψ χ : Fin 2 → GaussianInt) : (spin ψ χ).det = -(momentum ψ χ).det := by
  simp [spin, momentum, null, Matrix.det_fin_two]; ring

/-- **Spin turns with the momentum.** -/
theorem spin_transform (A : TwoAxes.M2) (ψ χ : Fin 2 → GaussianInt) :
    spin (A *ᵥ ψ) (A *ᵥ χ) = A * spin ψ χ * Aᴴ := by
  rw [spin, spin, null_mulVec, null_mulVec, Matrix.mul_sub, Matrix.sub_mul]

/-- Every product of two turned events is multiplied by `|det A|²`. -/
theorem mink_transform (A X Y : TwoAxes.M2) :
    mink (A * X * Aᴴ) (A * Y * Aᴴ) = A.det * star A.det * mink X Y := by
  rw [mink_eq_det, mink_eq_det, ← Matrix.add_mul, ← Matrix.mul_add, det_transform, det_transform,
    det_transform]
  ring

/-- The tick is a scaled unitary from the other side too. -/
theorem tick_unitary' (n : ℤ) (G : TwoAxes.M2) (ha : Gᴴ = -G) (ht : G.trace = 0) :
    ((n : GaussianInt) • 1 + G)ᴴ * ((n : GaussianInt) • 1 + G) = ((n : GaussianInt) ^ 2 + G.det) • 1 := by
  set c : GaussianInt := (n : GaussianInt)
  have hc : star c = c := by simp [c]
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hc, ha]
  have e : (c • (1 : TwoAxes.M2) + -G) * (c • 1 + G) = (c * c) • 1 - G * G := by
    simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, smul_smul,
      Matrix.neg_mul, smul_neg]
    abel
  rw [e, traceless_sq G ht, sub_eq_add_neg, ← neg_smul, neg_neg, ← add_smul, sq]

/-- The determinant of a traceless anti-Hermitian `G` is real. -/
theorem det_real (G : TwoAxes.M2) (ha : Gᴴ = -G) : star G.det = G.det := by
  rw [← Matrix.det_conjTranspose, ha, Matrix.det_neg]; simp

theorem mink_one (X : TwoAxes.M2) : mink X 1 = X.trace := by
  simp [mink, Matrix.trace_fin_two]; ring

/-- **A magnetic tick keeps the time axis**: the time component is multiplied by `s`. -/
theorem mink_time (W X : TwoAxes.M2) (s : GaussianInt) (h : Wᴴ * W = s • 1) :
    mink (W * X * Wᴴ) 1 = s * mink X 1 := by
  rw [mink_one, mink_one, Matrix.trace_mul_cycle, h, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
    smul_eq_mul]

/-- Four times the spatial dot product of two events. -/
def spatialDot (X Y : TwoAxes.M2) : GaussianInt := mink X 1 * mink Y 1 - 2 * mink X Y

/-- **A magnetic tick keeps the angle between spin and momentum**: every spatial dot product among turned events
is multiplied by the same `s²`, `s = n² + det G`. -/
theorem field_keeps_spin_angle (n : ℤ) (G : TwoAxes.M2) (ha : Gᴴ = -G) (ht : G.trace = 0) (X Y : TwoAxes.M2) :
    spatialDot (((n : GaussianInt) • 1 + G) * X * ((n : GaussianInt) • 1 + G)ᴴ)
        (((n : GaussianInt) • 1 + G) * Y * ((n : GaussianInt) • 1 + G)ᴴ) =
      ((n : GaussianInt) ^ 2 + G.det) ^ 2 * spatialDot X Y := by
  have hs : star ((n : GaussianInt) ^ 2 + G.det) = (n : GaussianInt) ^ 2 + G.det := by
    rw [star_add, det_real G ha, star_pow]; simp
  rw [spatialDot, spatialDot, mink_time _ _ _ (tick_unitary' n G ha ht), mink_time _ _ _ (tick_unitary' n G ha ht),
    mink_transform, tick_det n G ht, hs]
  ring


/-! ## The clock is the spin's turning

Rule 3's self-interaction, for a free charged particle, is the clock: the vector phase `(u, ū)` on the halves (§3c),
a mixing `H ↦ H·diag(u, ū)` of `H = [ψ χ]`. Spin is `S = ψψ† − χχ†`. They are one thing: the clock is a turn
generated by `S`, with `S` its axis.

* `clock_spin`: `2·H·diag(u, ū)·H† = (u + ū)·P + (u − ū)·S`, since `ψψ† = (P + S)/2` and `χχ† = (P − S)/2`.
* `clock_turn`: the clock acting on the halves from the right is the turn `R = ((u + ū)·P + (u − ū)·S)·adj P` acting
  from the left, scaled by `2 det P`: `R·H = 2 det P · H·diag(u, ū)`. At rest, `P = m`, `R` is
  `m((u + ū)·m + (u − ū)·S)`: a rotation about the spin axis.
* `clock_eigen`: `R` keeps each half's direction, turning `ψ` by `u` and `χ` by `ū`: its fixed null directions are
  the halves, so it turns the plane between them, the spin plane.
* `clock_opposite`: swapping the halves keeps `P`, reverses `S`, and turns the clock's sense: the clock `u` of
  `(χ, ψ)` is the clock `ū` of `(ψ, χ)`. Opposite spins are clocks turning opposite ways about one axis.
-/

/-- The clock's mixing: the vector phase `(u, ū)`. -/
def clockW (u : GaussianInt) : TwoAxes.M2 := !![u, 0; 0, star u]

/-- **The clock is generated by the spin**: `2·H·diag(u, ū)·H† = (u + ū)·P + (u − ū)·S`. -/
theorem clock_spin (u : GaussianInt) (ψ χ : Fin 2 → GaussianInt) :
    (2 : GaussianInt) • (halves ψ χ * clockW u * (halves ψ χ)ᴴ) =
      (u + star u) • momentum ψ χ + (u - star u) • spin ψ χ := by
  refine Matrix.ext fun a b => ?_
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  fin_cases a <;> fin_cases b <;> simp [halves, clockW, momentum, spin, null] <;> ring

/-- **The clock is a turn of the halves from the left**: `R·H = 2 det P · H·diag(u, ū)` with
`R = ((u + ū)·P + (u − ū)·S)·adj P`. -/
theorem clock_turn (u : GaussianInt) (ψ χ : Fin 2 → GaussianInt) :
    ((u + star u) • momentum ψ χ + (u - star u) • spin ψ χ) * (momentum ψ χ).adjugate * halves ψ χ =
      ((2 : GaussianInt) * (momentum ψ χ).det) • (halves ψ χ * clockW u) := by
  rw [← clock_spin, momentum_eq, Matrix.adjugate_mul_distrib, Matrix.det_mul]
  set H := halves ψ χ
  have h1 : Hᴴ * Hᴴ.adjugate = Hᴴ.det • 1 := Matrix.mul_adjugate _
  have h2 : H.adjugate * H = H.det • 1 := Matrix.adjugate_mul _
  calc (2 : GaussianInt) • (H * clockW u * Hᴴ) * (Hᴴ.adjugate * H.adjugate) * H
      = (2 : GaussianInt) • (H * clockW u * (Hᴴ * Hᴴ.adjugate) * (H.adjugate * H)) := by
        simp only [Matrix.smul_mul, Matrix.mul_assoc]
    _ = ((2 : GaussianInt) * (H.det * Hᴴ.det)) • (H * clockW u) := by
        rw [h1, h2]
        simp only [Matrix.mul_smul, Matrix.mul_one, smul_smul]

/-- **The clock's turn keeps each half's direction**: it multiplies `ψ` by `2 det P · u` and `χ` by
`2 det P · ū`. -/
theorem clock_eigen (u : GaussianInt) (ψ χ : Fin 2 → GaussianInt) :
    let R := ((u + star u) • momentum ψ χ + (u - star u) • spin ψ χ) * (momentum ψ χ).adjugate
    R *ᵥ ψ = ((2 : GaussianInt) * (momentum ψ χ).det * u) • ψ ∧
      R *ᵥ χ = ((2 : GaussianInt) * (momentum ψ χ).det * star u) • χ := by
  intro R
  have h := clock_turn u ψ χ
  have col : ∀ (M : TwoAxes.M2) (k : Fin 2), M *ᵥ (fun a => halves ψ χ a k) = fun a => (M * halves ψ χ) a k := by
    intro M k; funext a; simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  have hψ : ψ = fun a => halves ψ χ a 0 := by funext a; fin_cases a <;> rfl
  have hχ : χ = fun a => halves ψ χ a 1 := by funext a; fin_cases a <;> rfl
  constructor
  · conv_lhs => rw [hψ]
    rw [col, h]; funext a; fin_cases a <;> simp [halves, clockW] <;> ring
  · conv_lhs => rw [hχ]
    rw [col, h]; funext a; fin_cases a <;> simp [halves, clockW] <;> ring

/-- **Opposite spins are opposite clocks**: swapping the halves keeps the label, reverses the spin, and the clock `u`
of `(χ, ψ)` is the clock `ū` of `(ψ, χ)`. -/
theorem clock_opposite (u : GaussianInt) (ψ χ : Fin 2 → GaussianInt) :
    momentum χ ψ = momentum ψ χ ∧ spin χ ψ = -spin ψ χ ∧
      halves χ ψ * clockW u * (halves χ ψ)ᴴ = halves ψ χ * clockW (star u) * (halves ψ χ)ᴴ := by
  refine ⟨add_comm _ _, (neg_sub _ _).symm, ?_⟩
  refine Matrix.ext fun a b => ?_
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  fin_cases a <;> fin_cases b <;> simp [halves, clockW] <;> ring


/-! ## Magic is an odd prime in the scale

Read as qubit gates, the sketch's exact turns are scaled unitaries `W·W† = s`. The scale sorts them.

* `unit_scale_entries`: at scale 1 every entry is `0`, `±1` or `±i`. There are finitely many such `W`: the
  lattice's own symmetries, Pauli and phase gates and swaps.
* `hadamard_clifford`: at scale 2, `[1, 1; 1, −1]` is the Hadamard gate, and it takes `X` to `Z` and `Z` to `X`
  (times 2). It is Clifford.
* `tick5_not_clifford`: at scale 5, the tick `2 + G` of the internal clock takes `X` to `[−4, 3; 3, 4]`, which is no
  multiple of a Pauli. It is not Clifford: it is magic. As a gate it is `(2 − iY)/√5 = −i·Y·V`, a Pauli times the V
  gate `V = (1 + 2iY)/√5`.
* `tick5_never_closes`: no power of it is a scalar. Its eigenvalues are `2 ± i`, two Gaussian primes that are not
  associates, so `(2 + i)ᵏ = (2 − i)ᵏ` would have to hold, and in `ZMod 5`, where `i ↦ 2`, that reads `4ᵏ = 0`.
-/

/-- The Pauli matrices over the Gaussian integers. -/
def pauliX : TwoAxes.M2 := !![0, 1; 1, 0]
def pauliY : TwoAxes.M2 := !![0, -⟨0, 1⟩; ⟨0, 1⟩, 0]
def pauliZ : TwoAxes.M2 := !![1, 0; 0, -1]

/-- The Hadamard gate, kept as a pair with scale 2. -/
def hadamard : TwoAxes.M2 := !![1, 1; 1, -1]

/-- **Hadamard is Clifford**: scale 2, and it swaps `X` and `Z`. -/
theorem hadamard_clifford :
    hadamard * hadamardᴴ = (2 : GaussianInt) • 1 ∧
    hadamard * pauliX * hadamardᴴ = (2 : GaussianInt) • pauliZ ∧
    hadamard * pauliZ * hadamardᴴ = (2 : GaussianInt) • pauliX := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · refine Matrix.ext fun a b => ?_
    fin_cases a <;> fin_cases b <;> decide

theorem tick5_conj_X : tick5 * pauliX * tick5ᴴ = !![-4, 3; 3, 4] := by
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;> decide

/-- **The scale-5 tick is not Clifford**: it takes `X` to no multiple of a Pauli. -/
theorem tick5_not_clifford (c : GaussianInt) :
    ∀ P ∈ [1, pauliX, pauliY, pauliZ], tick5 * pauliX * tick5ᴴ ≠ c • P := by
  intro P hP h
  rw [tick5_conj_X] at h
  have h00 := congrFun (congrFun h 0) 0
  have h01 := congrFun (congrFun h 0) 1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl | rfl <;>
    simp [pauliX, pauliY, pauliZ] at h00 h01

theorem eigen_pow (A : TwoAxes.M2) (v : Fin 2 → GaussianInt) (l : GaussianInt) (h : A *ᵥ v = l • v) (k : ℕ) :
    A ^ k *ᵥ v = l ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, ih, smul_smul, pow_succ, mul_comm]

/-- The map ℤ[i] → ZMod 5 with `i ↦ 2`, which sends `2 − i` to 0. -/
def toZMod5 : GaussianInt →+* ZMod 5 := Zsqrtd.lift ⟨2, by decide⟩

theorem toZMod5_plus : toZMod5 ⟨2, 1⟩ = 4 := by decide

theorem toZMod5_minus : toZMod5 ⟨2, -1⟩ = 0 := by decide

/-- **The scale-5 tick never closes**: no power of it is a scalar. -/
theorem tick5_never_closes (k : ℕ) (hk : k ≠ 0) (c : GaussianInt) : tick5 ^ k ≠ c • 1 := by
  intro h
  have hv : tick5 *ᵥ ![1, -⟨0, 1⟩] = (⟨2, 1⟩ : GaussianInt) • ![1, -⟨0, 1⟩] := by
    funext a; fin_cases a <;> decide
  have hw : tick5 *ᵥ ![1, ⟨0, 1⟩] = (⟨2, -1⟩ : GaussianInt) • ![1, ⟨0, 1⟩] := by
    funext a; fin_cases a <;> decide
  have e1 : c = (⟨2, 1⟩ : GaussianInt) ^ k := by
    simpa [h, Matrix.smul_mulVec] using congrFun (eigen_pow _ _ _ hv k) 0
  have e2 : c = (⟨2, -1⟩ : GaussianInt) ^ k := by
    simpa [h, Matrix.smul_mulVec] using congrFun (eigen_pow _ _ _ hw k) 0
  have heq : (⟨2, 1⟩ : GaussianInt) ^ k = (⟨2, -1⟩ : GaussianInt) ^ k := e1.symm.trans e2
  have := congrArg toZMod5 heq
  rw [map_pow, map_pow, toZMod5_plus, toZMod5_minus, zero_pow hk] at this
  have one : (4 : ZMod 5) ^ k * 4 ^ k = 1 := by rw [← mul_pow]; exact (show (4 * 4 : ZMod 5) = 1 by decide) ▸ one_pow k
  rw [this, zero_mul] at one
  exact absurd one (by decide)

/-- A Gaussian integer of norm at most 1 is `0` or a unit. -/
theorem norm_le_one (x : GaussianInt) (h : x.norm ≤ 1) :
    x = 0 ∨ x = 1 ∨ x = -1 ∨ x = ⟨0, 1⟩ ∨ x = ⟨0, -1⟩ := by
  obtain ⟨r, i⟩ := x
  rw [Zsqrtd.norm_def] at h
  simp only at h
  have hr : -1 ≤ r ∧ r ≤ 1 := by constructor <;> nlinarith [mul_self_nonneg i, mul_self_nonneg (r - 1)]
  have hi : -1 ≤ i ∧ i ≤ 1 := by constructor <;> nlinarith [mul_self_nonneg r, mul_self_nonneg (i - 1)]
  obtain ⟨hr1, hr2⟩ := hr
  obtain ⟨hi1, hi2⟩ := hi
  interval_cases r <;> interval_cases i <;> simp [Zsqrtd.ext_iff] at h ⊢

/-- **At scale 1 every entry is `0` or a unit**: the lattice's own symmetries, finitely many. -/
theorem unit_scale_entries (W : TwoAxes.M2) (h : W * Wᴴ = 1) (a b : Fin 2) :
    W a b = 0 ∨ W a b = 1 ∨ W a b = -1 ∨ W a b = ⟨0, 1⟩ ∨ W a b = ⟨0, -1⟩ := by
  apply norm_le_one
  have hrow := congrFun (congrFun h a) a
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hrow
  rw [← Zsqrtd.norm_eq_mul_conj, ← Zsqrtd.norm_eq_mul_conj] at hrow
  have hre := congrArg Zsqrtd.re hrow
  simp at hre
  have n0 := Zsqrtd.norm_nonneg (by norm_num) (W a 0)
  have n1 := Zsqrtd.norm_nonneg (by norm_num) (W a 1)
  fin_cases b <;> simp <;> omega

/-! ## Emission: a kick radiates, and the radiation interferes

The rule tried (particles.md §3g): whenever a charge's label changes from `P` to `P'`, by a mirror or by a field
step, it emits in each light direction `K` the amplitude `q·(P'/(P'·K) − P/(P·K))`, and amplitudes from every kick
add as spinors (photons interfere, `photons_interfere`). Cleared of denominators the amplitude is
`J = (P·K)·P' − (P'·K)·P`.

* `kick_transverse`: `J·K = 0`. The amplitude is a real photon's polarization, because the same charge enters both
  terms.
* `kicks_telescope`: at a common phase, the amplitudes of many small kicks sum to that of the net kick.
* `field_square`: `F² = ((e + ib)·(e + ib))·1`, so a radiation field (`|e| = |b|`, `e ⊥ b`) is nilpotent: it is one
  spinor squared, whose phase carries the helicity.
-/

/-- **A kick's radiation is transverse**: `(P·K)·P' − (P'·K)·P` is orthogonal to `K`. -/
theorem kick_transverse (P P' K : TwoAxes.M2) :
    mink (mink P K • P' - mink P' K • P) K = 0 := by
  simp only [mink, Matrix.trace_sub, Matrix.trace_smul, Matrix.sub_mul, Matrix.smul_mul, smul_eq_mul]
  ring

/-- **Many small kicks radiate as their net kick**, at a common phase: the soft factors telescope. -/
theorem kicks_telescope {G : Type*} [AddCommGroup G] (f : ℕ → G) (N : ℕ) :
    ∑ n ∈ Finset.range N, (f (n + 1) - f n) = f N - f 0 :=
  Finset.sum_range_sub f N

/-- **The square of a field**: `((e + ib)·σ)² = ((e + ib)·(e + ib))·1`. -/
theorem field_square (e₁ e₂ e₃ b₁ b₂ b₃ : ℤ) :
    fieldOf e₁ e₂ e₃ b₁ b₂ b₃ * fieldOf e₁ e₂ e₃ b₁ b₂ b₃ =
      (((e₁ ^ 2 + e₂ ^ 2 + e₃ ^ 2 - (b₁ ^ 2 + b₂ ^ 2 + b₃ ^ 2) : ℤ) : GaussianInt) +
        gi * ((2 * (e₁ * b₁ + e₂ * b₂ + e₃ * b₃) : ℤ) : GaussianInt)) • 1 := by
  refine Matrix.ext fun a b => ?_
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply]
  fin_cases a <;> fin_cases b <;>
    simp [fieldOf, event, gi] <;> refine Zsqrtd.ext ?_ ?_ <;> simp [sq] <;> ring

/-! ## A photon's energy and its frequency: one constant

Two things add up in every meeting: labels, by rule (§3), and phase gradients, because the rule is the same at every
lattice site (translation invariance; on a lattice, modulo the reciprocal lattice). If each particle's phase gradient
is parallel to its label, `k = μ·P`, the two laws together force one `μ` for all, `1/ħ` (particles.md §3h).

* `null_mink`: two light rays have Minkowski product `c·c̄`, `c = det[ψ φ]`, so they are orthogonal only when
  parallel. A photon's phase, constant along its own ray, has a null gradient orthogonal to the ray, hence parallel.
* `one_ratio`: a meeting that keeps both laws and turns the photon (`K' ∦ K`) gives the photon the electron's ratio.
-/

/-- **Two light rays are orthogonal only when parallel**: `mink (ψψ†) (φφ†) = |det[ψ φ]|²`. -/
theorem null_mink (ψ φ : Fin 2 → GaussianInt) :
    mink (null ψ) (null φ) = coupling ψ φ * star (coupling ψ φ) := by
  rw [mink_eq_det, ← mass_eq_coupling, momentum, null_eq_nullR, null_eq_nullR, nullR_det, nullR_det]
  ring

/-- **One ratio for all**: if labels are kept, `P + K = P' + K'`, and phase gradients are kept with the electron's
ratio `e` on both sides and the photon's `a` before and `b` after, `(a − e)·K = (b − e)·K'`; a photon that is
turned, `K ∦ K'`, then has `a = b = e`. -/
theorem one_ratio {F : Type*} [_root_.Field F] {ι : Type*} (a b e : F) (K K' : ι → F)
    (h : ∀ n, (a - e) * K n = (b - e) * K' n) (i j : ι) (hind : K i * K' j - K j * K' i ≠ 0) :
    a = e ∧ b = e := by
  have h1 : (a - e) * (K i * K' j - K j * K' i) = 0 := by linear_combination K' j * h i - K' i * h j
  have h2 : (b - e) * (K i * K' j - K j * K' i) = 0 := by linear_combination K j * h i - K i * h j
  exact ⟨sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hind),
    sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hind)⟩

end AlgebraicPhysics.Particles
