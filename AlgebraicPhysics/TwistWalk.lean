import AlgebraicPhysics.Z12Walk
import AlgebraicPhysics.Perp12

/-!
# The Galois-twisted hop on ℤ[ζ₁₂]

`Z12Walk.lean` puts a walk's sites in `ℤ[ζ₁₂]`. Its velocity there lies in a plane, because a hop's spin axis
`[1, d̄; d, 1]` is the hop's own direction read as a phase, and phases are planar. `TessWalk.lean` found that rung 1's
step needs one thing beyond translations and multiplication: the flip `j ↦ −j`, a ring automorphism. This file allows
the same here: operators `T(a, b) : ψ ↦ a·ψ + b·σ(ψ)`, multiplication plus a Galois automorphism `σ` of `ℤ[ζ₁₂]`.
This is `CC.twist` again: a commutative ring, composed with its conjugation counted.

**The twisted pairs.** With `σ = σ₅ : ζ ↦ ζ⁵`, which fixes `i` and conjugates `ω` (`Perp12.perp_zeta`, `sig5_i`, `sig5_omega`),
the operators compose as the pairs `(a, b)·(c, d) = (a·c + b·σ(d), a·d + b·σ(c))` (`act_tmul`).

**Three anticommuting reflections.** `√3 = ζ − ζ⁵` and `√−3 = 1 + 2ω` are both negated by `σ₅`. So `T(√3, 0)`,
`T(0, 1)` and `T(0, √−3)` anticommute in pairs, with squares `3`, `1` and `3` (`clifford_triple`). Read on the
block `(σ₁ψ, σ₅ψ)` they are `σ_z`, `σ_x`, `σ_y` up to scale: a spin axis can point anywhere in 3D. The axes are
`T(α·√3, b)` with `b ∈ ℤ[ω]`, a reflection at scale `N = 3α² + |b|²` (`tw_sq`, and `axes_four`, `axes_twelve` for the
scales the bench uses).

**Why complex conjugation stays planar.** `Z12Walk`'s projector is the twist by `σ₁₁ = star`. A multiplier that
anticommutes with that twist has `star a = −a`, and then `a·a = −a·star a`, minus a norm (`star_anticomm`), so it is
never a reflection. Under `σ₅` the multiplier `√3` anticommutes and squares to `+3` (`sig5_sqrt3`). The fixed field
of `σ₁₁` is real, `ℚ(√3)`; that of `σ₅` is `ℚ(i)`, where `−1` is a square, which is what a third axis needs.

**The inert line.** Six hops along `1, ζ, …, ζ⁵` with twisted axes give a velocity map of rank 3. The bench
(`tools/TwistWalkBench.java`) finds the isotropic ones from scale 12 on, all with the inert direction `√3·ζᵐ`. Along
`√3` only the hops `ζ` and `ζ⁵` see a phase, since they differ by `√3` (`zeta_sub_zeta5`). Isotropy forces their
axes equal, and then the tick is the identity along that whole momentum line.
-/

namespace AlgebraicPhysics.TwistWalk

open Motion Charge12 Lattice12 Perp12

/-! ## `σ₅`, `√3` and `√−3`

`σ₅ : ζ ↦ ζ⁵` is `Perp12.perp`, the map to the perpendicular view; here it acts on values. It fixes `i` and sends
`ω ↦ ω² = −1 − ω`. -/

/-- `sig5` is `Perp12.perp`. -/
abbrev sig5 : Z12 → Z12 := perp

theorem sig5_add (x y : Z12) : sig5 (x + y) = sig5 x + sig5 y := by
  ext <;> simp [perp, add_def] <;> ring

theorem sig5_mul (x y : Z12) : sig5 (x * y) = sig5 x * sig5 y := perp_mul x y

theorem sig5_sig5 (x : Z12) : sig5 (sig5 x) = x := perp_perp x

/-- `σ₅` as a ring automorphism of `ℤ[ζ₁₂]`. -/
def sig5Hom : Z12 ≃+* Z12 where
  toFun := sig5
  invFun := sig5
  left_inv := sig5_sig5
  right_inv := sig5_sig5
  map_mul' := sig5_mul
  map_add' := sig5_add

theorem sig5_i : sig5 (gauss gi) = gauss gi := perp_gauss gi
theorem sig5_omega : sig5 ⟨0, 1⟩ = ⟨-1, -1⟩ := by decide

/-- `√−3 = 1 + 2ω`, in `ℤ[ω]`. -/
def rt3 : Z12 := ⟨1, 2⟩

theorem rt3_sq : rt3 * rt3 = -3 := by decide

/-- **`σ₅` negates `√3`**, and `√3` squares to `+3`. -/
theorem sig5_sqrt3 : sig5 sqrt3 = -sqrt3 ∧ sqrt3 * sqrt3 = 3 := by decide

theorem sig5_rt3 : sig5 rt3 = -rt3 := by decide

/-- **The hops `ζ` and `ζ⁵` differ by `√3`**, the inert direction (`Perp12.sqrt3_eq`). -/
theorem zeta_sub_zeta5 : zeta - zpow zeta 5 = sqrt3 := sqrt3_eq.symm

/-! ## The twisted operators -/

/-- `T(a, b) : ψ ↦ a·ψ + b·σ₅(ψ)`. -/
def act (x : Z12 × Z12) (ψ : Z12) : Z12 := x.1 * ψ + x.2 * sig5 ψ

/-- **Their composition**: the commutative product with the conjugation counted. -/
def tmul (x y : Z12 × Z12) : Z12 × Z12 := (x.1 * y.1 + x.2 * sig5 y.2, x.1 * y.2 + x.2 * sig5 y.1)

theorem act_tmul (x y : Z12 × Z12) (ψ : Z12) : act (tmul x y) ψ = act x (act y ψ) := by
  simp only [act, tmul, sig5_add, sig5_mul, sig5_sig5]
  ring

/-- **A twisted pair squares to a multiplication** when its multiplier is odd under `σ₅`. -/
theorem tw_sq (a b : Z12) (h : sig5 a = -a) : tmul (a, b) (a, b) = (a * a + b * sig5 b, 0) := by
  simp only [tmul, h, Prod.mk.injEq, true_and]
  ring

/-- **Three anticommuting reflections**, `T(√3, 0)`, `T(0, 1)`, `T(0, √−3)`, with squares `3`, `1`, `3`. -/
theorem clifford_triple :
    let X : Z12 × Z12 := (sqrt3, 0)
    let Y : Z12 × Z12 := (0, 1)
    let Z : Z12 × Z12 := (0, rt3)
    tmul X X = (3, 0) ∧ tmul Y Y = (1, 0) ∧ tmul Z Z = (3, 0) ∧
      tmul X Y = -tmul Y X ∧ tmul X Z = -tmul Z X ∧ tmul Y Z = -tmul Z Y := by
  decide

/-- **Scale 4**: the axes `(b, √3·α)` with `|b| = 1`, `α = ±1` tilt 60° out of the plane. -/
theorem axes_four : tmul (sqrt3, 1) (sqrt3, 1) = (4, 0) ∧ tmul (sqrt3, ⟨0, 1⟩) (sqrt3, ⟨0, 1⟩) = (4, 0) := by
  decide

/-- **Scale 12**, where the bench first finds an isotropic walk: the pole `2√3`, and `√3` with `b = −3 − 3ω`. -/
theorem axes_twelve :
    tmul (sqrt3 + sqrt3, 0) (sqrt3 + sqrt3, 0) = (12, 0) ∧
      tmul (-sqrt3, ⟨-3, -3⟩) (-sqrt3, ⟨-3, -3⟩) = (12, 0) := by
  decide

/-- **Complex conjugation's twist stays planar**: a multiplier that anticommutes with it is odd under `star`, and
then its square is minus its norm. -/
theorem star_anticomm (a : Z12) (h : star a = -a) : a * a = -(a * star a) := by
  rw [h]; ring

end AlgebraicPhysics.TwistWalk
