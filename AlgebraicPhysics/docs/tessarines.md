# Tessarines, spinors and spacetime

Part of the [`AlgebraicPhysics`](../README.md) experiment. This page walks through its latest results in
plain terms. The [hypothesis document](hypothesis.md), Section 4, "Space: the tessarine as a spinor (3+1)",
has the full statements and the physics they are meant to match; this page explains them.

Every result here is proved in Lean over the integers or the Gaussian integers. Nothing is divided out:
where classical treatments take a ratio, the pair is kept, and what the ratio would have discarded stays in
the coordinates as a scale.

## The idea in one paragraph

A tessarine is `a + b·i + c·j + d·k` with integer `a, b, c, d`, where `i² = −1`, `j² = +1`, `k = i·j`, and
all the units commute, so `k² = −1`. Seen one way it is a number with four coordinates. Seen another way it
is a **pair of complex numbers**, and a pair of complex numbers is exactly what physics calls a 2-spinor,
the object that describes a direction in space with its spin. The question this work asks is how much of
3+1-dimensional spacetime that one reading delivers. So far it gives rotations and boosts, the
Thomas–Wigner rotation, light rays and events, infinitesimal directions, left- and right-handed Weyl
spinors, the Clifford relation of the Dirac matrices with its Lorentz covariance, the Dirac current, and a
lattice gauge coupling, each as a theorem about the tessarine arithmetic.

## The split: a tessarine is a spinor

Write `e₊ = (1 + j)/2` and `e₋ = (1 − j)/2`. These are idempotents: `e₊² = e₊`, `e₋² = e₋`, `e₊·e₋ = 0`.
Every tessarine splits as `x = x₊·e₊ + x₋·e₋`, with `x₊ = (a + c) + (b + d)·i` and
`x₋ = (a − c) + (b − d)·i`, two Gaussian integers. On the two halves `j` acts as `+1` and `−1`, so `k`
acts as `i` and `−i`.

The split is multiplicative and loses nothing (`plus_mul`, `minus_mul`, `split_inj`). So a tessarine is
the spinor `(z₊, z₋)`, and the ratio `z₊ : z₋` is a point of the Riemann sphere, a **direction** in
three-dimensional space. The scale of the pair is kept beside the direction, the way an intensity is kept
beside a ray.

| term | meaning here |
|---|---|
| spinor | the pair `(z₊, z₋)`, two Gaussian integers |
| direction | the ratio `z₊ : z₋`; two spinors share one when `ψ₊·φ₋ = ψ₋·φ₊` (`samePoint`) |
| class on points, `t` | `trace²/det` of a map, which reads only what it does to directions: identity, rotation (elliptic), boost (hyperbolic) or spiral (loxodromic) |
| class on pairs | what the same map does with the scale kept, which points never see |

## Stage 1: multiplication moves directions (`Spinor.lean`)

Multiplying by a tessarine `x` sends `(z₊, z₋)` to `(x₊·z₊, x₋·z₋)` (`act_spinor`), so it scales the
direction by `ρ = x₊/x₋`. For **every** tessarine, the class of the map on points is the class of that one
multiplier `ρ` (`classify_mat`):

| element | `ρ` | on directions | Lean |
|---|---|---|---|
| `i`, or any Gaussian scalar | `1` | nothing: an overall phase, hidden in the pair | `scalar_samePoint` |
| `j`, `k` | `−1` | a half turn | `j_k_halfTurn` |
| `a + c·k`, `c ≠ 0` | `(a + c·i)²`, up to a positive scale | a rotation by twice the angle of `a + c·i` | `kType_elliptic` |
| `a + c·j`, `0 < \|c\| < \|a\|` | a positive real | a boost | `jType_boost` |
| `a + c·j`, `0 < \|a\| < \|c\|` | a negative real | a boost with a half turn, a spiral | `jType_loxodromic` |
| a rotation times a boost | neither | a spiral, e.g. `(1 + k)(2 + j) = 2 + i + j + 2k` | `rotation_boost_loxodromic`, `spiral_example` |

So `k` is the rotation unit, `j` the boost unit, and `i` the phase that acts on both halves alike. These
are statements about single elements. The flows `e^(θk)` and `e^(θj)` are not exact over the integers and
are not formalized.

## Stage 2: one axis, then two (`TwoAxes.lean`)

In spinor coordinates a tessarine is the diagonal matrix `diag(x₊, x₋)` (`tessDiag_mul`). Every tessarine
therefore moves directions about the same axis, the one through `0` and `∞`, and tessarines commute. The
round trip `A·B·A⁻¹·B⁻¹` of two of them is a scalar, the identity on directions (`comm_tessDiag`). The
inverse is taken as the adjugate `det A · A⁻¹`, which stays in the Gaussian integers and acts the same on
points.

A second axis, through `±1`, needs matrices that mix `z₊` and `z₋`: the rotation `[1 i; i 1]` and the boost
`[2 1; 1 2]`. Against the rotation `1 + k` and the boost `2 + j` on the first axis:

| round trip | residual | `t` | class | Lean |
|---|---|---|---|---|
| two elements on one axis | a scalar | `4` | identity | `comm_tessDiag` |
| quarter turns about the two axes | `[2+2i −2−2i; 2−2i 2−2i]` | `1` | a turn by 120° | `rotation_loop` |
| boosts along the two axes | `[3 12; −4 11]` | `196/81` | a rotation, `cos(φ/2) = 7/9` | `boost_loop_rotation` |
| a rotation about one, a boost along the other | `[8−2i −4+4i; −4−4i 8+2i]` | `64/9` | a boost | `rotation_boost_loop` |

One axis leaves no residual, and two axes do. A closed loop of boosts leaves a rotation: the Thomas–Wigner
rotation of special relativity. The hypothesis document reads time as such a residual, so this is where
non-commutativity, and possibly time, enters. It is checked for one pair of axes and these elements.

## Stage 3: spinors square to light rays (`Spacetime.lean`)

An event `(T, X, Y, Z)` is the Hermitian matrix `[T + Z, X − iY; X + iY, T − Z]`, in doubled coordinates so
that everything stays integral. Its determinant is the Minkowski form `T² − X² − Y² − Z²` (`det_event`).

- A map `A` acts by `H ↦ A·H·A†`. The result is still an event, and its determinant is multiplied by
  `|det A|²` (`transform_hermitian`, `det_transform`). The Minkowski form is kept up to the unquotiented
  scale, rather than exactly, because nothing has been divided out.
- A spinor `ψ` gives `ψψ†`, an event with determinant `0`: a **light ray** (`null_hermitian`, `null_det`).
  It transforms as an event, `(Aψ)(Aψ)† = A·ψψ†·A†` (`null_mulVec`). Its coordinates are
  `T = |ψ₀|² + |ψ₁|²`, `Z = |ψ₀|² − |ψ₁|²`, `X + iY = 2ψ₁·conj(ψ₀)`, with `T² = X² + Y² + Z²`
  (`lightRay_null`).
- A real spinor `(q, p)` gives `(q² + p², 2pq, 0, q² − p²)`: the 2D squaring map `(p, q) ↦ (2pq, q² − p²)`
  behind the whole pair model is the slice `Y = 0` of this one (`real_lightRay`).
- In tessarine terms `ψψ†` uses two of the three conjugations. `conjI` flips `i` and `k` and conjugates
  both halves; `conjJ` flips `j` and `k` and swaps them; `conjIJ` does both. The diagonal of `ψψ†` is
  `x · conjI x` and the off-diagonal `x · conjIJ x` (`null_tess`).
- On events `1 + k` is a quarter turn about `Z`, scaled by `2`, and `2 + j` is the boost
  `(T, Z) ↦ (5T + 4Z, 4T + 5Z)` scaled by `3`: `γ = 5/3`, Doppler factor `3` (`rotZ_event`, `boostZ_event`).

## Stage 4: directions near a pole (`Orders.lean`)

The zero layer (`Zero.lean`) has one free infinitesimal `ε` and `ω = 1/ε`, and ranks every value by its
**order**, the power of `ε`. Spinor components can carry orders too.

- Scaling a spinor adds the same order to both components and leaves the **direction's order**
  `ord ψ₀ − ord ψ₁` unchanged (`ord_scale`, `dirOrd_scale`). A shared order is scale.
- The direction `ψ₀/ψ₁` has that order (`ord_ratio`). Positive means infinitesimally near the pole `0`,
  negative means near `∞`.
- The light ray's components `T + Z = 2ψ₀²`, `T − Z = 2ψ₁²`, `X = 2ψ₀ψ₁` have orders `2·ord ψ₀`,
  `2·ord ψ₁` and `ord ψ₀ + ord ψ₁` (`ray_orders`), so a direction of order `d` leans off the pole by an
  angle of order `εᵈ`.
- With complex components read by their leading terms `c·εⁿ`, a spinor has a **shadow**: `(0 : 1)`,
  `(1 : 0)` or `(c₀ : c₁)`. Scaling leaves it, and finite tessarines commute with taking it
  (`shadow_scale`, `shadow_act`).
- The boost with Doppler factor `ω` sends every direction not already near `0` to `∞` (`headlight`). This
  is the headlight effect of a boost at `v → c`: everything the observer sees bunches toward the direction
  of motion.

Only the real slice has components that are full values of `Zero.lean`, whose coefficients are rational.
Complex components are handled by leading terms only.

## Stage 5: the Dirac version (`Dirac.lean`)

Make each spinor component a full tessarine, eight integers in all, and build the transformation entries
as `a + c·k`. Split every component into its `e₊` and `e₋` halves. One matrix then acts as `A` on the left
half and as its conjugate `A*` on the right half (`dact_left`, `dact_right`).

| physics | here | Lean |
|---|---|---|
| left-handed Weyl spinor | the left half | `weylR_dact` |
| right-handed Weyl spinor | the right half turned by `E = [0, 1; −1, 0]`, since `E·A* = (adj A)†·E` | `E_conj`, `weylR_dact` |
| `γ⁵`, chirality | `j`: fixes the left half, negates the right, commutes with every transformation | `chirality`, `dact_chiral` |
| chiral projectors | `1 + j` and `1 − j`, each annihilating one half | `chiral_projectors` |
| vector and axial phase | `i` multiplies both halves by `i`; `k` by `i` and `−i` | `phases` |
| parity | `conjJ` in every component: swaps the halves and turns `A` into `A*` | `parity_halves`, `parity_dact` |
| the two currents | the left current is an event; the right one is its mirror `(T, −X, −Y, −Z)`, which is the adjugate | `left_current`, `right_current`, `adj_event` |
| Dirac mass term | the pairing of the right-handed spinor with the left half, multiplied by `det A` alone | `mass_pairing` |

So the eight-integer construction the hypothesis document proposed does reproduce a Dirac spinor, with
`j` as chirality, and the mass term is invariant when `det A = 1`.

## Stage 6: the Clifford relation (`Clifford.lean`)

Built only from tessarine operations, `γ^μ ψ = j · (Γ_μ ⋆ conjJ ψ)` with `Γ_μ = σ^μ·E`, the four gammas
satisfy the Clifford relation `γ^μγ^ν + γ^νγ^μ = 2η^{μν}` for all sixteen pairs. `i·γ⁰γ¹γ²γ³ = −j`, so the
tessarine `j` is `γ⁵` here too, and it anticommutes with every `γ^μ`. The Dirac operator
`p̸ = Σ p_μ γ^μ` squares to the Minkowski form, `p̸p̸ = p·p`; so `p̸ψ = mψ` forces the mass shell
`p·p = m²`, and `(1, −j)` is a particle at rest.

## Stage 7: Lorentz covariance (`Covariance.lean`)

The gammas have to transform correctly when a Lorentz map acts on the spinor. A matrix `A` acts on spinors
as `S = A ⋆`, and `adj A ⋆` undoes it exactly, up to multiplying by the tessarine `det A`. The adjugate
stands in for the inverse again, so nothing leaves the integers. `S` carries the gamma of `H·E` to the
gamma of `A·H·A†·E`. The Dirac operator is `p̸ = H(p)·E`, with `H(p)` the event of `p` from Stage 3. So
whenever `A` carries the event of `p` to that of `q`, `S·p̸·S̃ = q̸`: the gammas transform as a 4-vector,
with the unquotiented scale `|det A|²`. This is checked concretely for the quarter turn `1 + k` and the
boost `2 + j`.

So the Dirac equation holds in every frame (`dirac_frame`). If `p̸ψ = mψ`, and `A` has an integer
determinant `d` and carries the event of `p` to that of `q`, then `q̸(Sψ) = (d·m)(Sψ)`: the transformed
spinor solves the equation for the transformed momentum, with the mass scaled by `d`. Boosting the particle
at rest `(1, −j)` by `2 + j` gives a moving particle with integer energy 5, momentum 4 and mass 3, so
`5² − 4² = 3²` (`moving_particle`).

## Stage 8: the Dirac current (`Current.lean`)

A Dirac particle carries a current: its density and the direction it flows. Defined from the gammas alone,
the current is `ψ̄γ^μψ = tr(σ̄^μ·J(ψ))`, where `J(ψ) = L·L† + R*·R*†` adds the light ray of the left half
to that of the conjugated right half (`current_gamma`). Under a spinor map it moves as an event,
`J(Sψ) = A·J(ψ)·A†` (`current_vector`), so the current is a 4-vector. Its determinant is
`|L₀R₁* − L₁R₀*|² ≥ 0` (`current_det`): a sum of two light rays is never spacelike, so the current never
flows faster than light.

For the particle at rest `(1, −j)`, the current is pure density, `event(2, 0, 0, 0)` (`rest_current`).
Boosted by `2 + j`, it is `event(10, 0, 0, 8) = 2·(5, 0, 0, 4)` (`moving_current`): it flows along `Z` at
`4/5`, the speed of the moving particle of Stage 7.

## Stage 9: coupling to a gauge field (`Gauge.lean`)

So far the spinor has been free. Electromagnetism couples it to a field, and on a lattice the field lives
on the links between sites. Here the lattice is `ℤ⁴`, each site carries a tessarine spinor, and each link
carries a Gaussian unit `1`, `i`, `−1` or `−i`, a `Z4` phase. The lattice Dirac operator hops along every
link, multiplying by the link's phase:
`(D_U ψ)(x) = Σ_μ γ^μ (U_μ(x)·ψ(x + e_μ) − U_μ(x − e_μ)*·ψ(x − e_μ))`.

- Every `γ^μ` commutes with the vector phase `i` (`gamma_cs`). So changing the phase of the spinor at each
  site, and the links to match, leaves the equation exactly unchanged, with or without a mass term
  (`gauge_covariant`, `dirac_gauge`). Over the integers this is exact, not approximate.
- The field strength is the **plaquette**, the product of the links around the smallest square: the
  residual of the smallest round trip, as in Stage 2. It is gauge invariant (`plaquette_gauge`).
- The Landau field `U₂(x) = i^(x₁)` has plaquette `i` everywhere (`landau_plaquette`): a uniform magnetic
  field. No change of gauge removes it (`landau_not_pure_gauge`).

## What is open

- **Flows.** `e^(θX)` is not exact over the integers. Every result is about single elements.
- **Complex components over `ε`** beyond leading terms, which need complex coefficients in the zero layer.
- **The gauge coupling beyond `Z4`.** `Z6` phases, which the Eisenstein charge side needs, the continuum
  limit, and the doublers of the lattice Dirac operator.
- **"Exactly four square roots of `k`"**, and the tessarine and `ℤ[ζ₁₂]` embeddings of the Eisenstein
  layer that the charge side needs.
- **The link to `CottLean`.** `CottLean`'s bicomplex integers `C(C, C)` (`Nested/Bicomplex.lean`) are this
  algebra, with their `i·j` in the role of the tessarine `j`, but no theorem connects the two yet.

The status of every claim, and the test plan, are in the [hypothesis document](hypothesis.md).
