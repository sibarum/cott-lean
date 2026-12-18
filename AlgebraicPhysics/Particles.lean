import AlgebraicPhysics.Spacetime
import AlgebraicPhysics.SpinSign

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
* `momentum_transform`: the two-spinor label transforms as an event, `A·P·A†`.
* `phase_invisible`: a phase `u` with `u·ū = 1` leaves `ψψ†` unchanged: the label forgets the type.
-/

open Matrix

/-- The label of a particle with spinor halves `ψ`, `χ`: `ψψ† + χχ†`. -/
def momentum (ψ χ : Fin 2 → GaussianInt) : TwoAxes.M2 := null ψ + null χ

/-- The coupling of the halves: `det [ψ χ]`. -/
def coupling (ψ χ : Fin 2 → GaussianInt) : GaussianInt := ψ 0 * χ 1 - ψ 1 * χ 0

/-- **Mass is the coupling of the halves**: `det (ψψ† + χχ†) = c · c̄`. -/
theorem mass_eq_coupling (ψ χ : Fin 2 → GaussianInt) :
    (momentum ψ χ).det = coupling ψ χ * star (coupling ψ χ) := by
  rw [Matrix.det_fin_two]
  simp only [momentum, null, coupling, Matrix.add_apply, of_apply, cons_val', cons_val_zero, cons_val_one,
    empty_val', cons_val_fin_one, star_sub, star_mul']
  ring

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

/-- The two-spinor label transforms as an event. -/
theorem momentum_transform (A : TwoAxes.M2) (ψ χ : Fin 2 → GaussianInt) :
    momentum (A *ᵥ ψ) (A *ᵥ χ) = A * momentum ψ χ * Aᴴ := by
  rw [momentum, momentum, null_mulVec, null_mulVec, Matrix.mul_add, Matrix.add_mul]

/-- **The label forgets the type**: a phase `u` with `u·ū = 1` leaves `ψψ†` unchanged. -/
theorem phase_invisible (u : GaussianInt) (hu : u * star u = 1) (ψ : Fin 2 → GaussianInt) :
    null (fun a => u * ψ a) = null ψ := by
  have key : ∀ x y : GaussianInt, u * x * star (u * y) = x * star y := by
    intro x y; rw [star_mul']; linear_combination (x * star y) * hu
  refine Matrix.ext fun a b => ?_
  fin_cases a <;> fin_cases b <;> exact key _ _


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

end AlgebraicPhysics.Particles
