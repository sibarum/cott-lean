import AlgebraicPhysics.Spacetime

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

end AlgebraicPhysics.Particles
