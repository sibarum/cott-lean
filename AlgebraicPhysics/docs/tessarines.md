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
lattice gauge coupling with `Z4` and `Z12` phases, vector and axial, with its doublers and the Ginsparg–Wilson
relation, each as a theorem about the tessarine arithmetic. The charge side, where `3(B − L)` comes from, has its
own page, [Where 3(B − L) comes from](charges.md).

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

## Stage 10: `Z12` link phases and charges (`Lattice12.lean`)

`Z4` is the Gaussian phase. The charge side needs the Eisenstein `Z6` as well, and both live in `ℤ[ζ₁₂]`, whose
roots of unity are `Z12` (`Charge12.lean`, explained in [Where 3(B − L) comes from](charges.md)). A spinor over
`ℤ[ζ₁₂]` is a pair `ψ₀ + ψ₁·ω` of tessarine spinors. The gammas act on each part and commute with every scalar
`a + b·ω`, so Stage 9's operator carries over with links in `Z12`.

- The operator is exactly gauge invariant, with and without mass (`gauge_covariant12`, `dirac_gauge12`).
- **One link field carries every charge.** A field of charge `q` hops with `U^q` and transforms by `g^q` when the
  links are gauged by `g`, and its operator stays exactly covariant (`charge_covariant`). A quark (`q = 1`) and a
  lepton (`q = −3 ≡ 9`) sit on the same links, and a field of charge `q` sees the plaquette's `q`-th power.
- The field `U₂(x) = ζ^(x₁)` has plaquette `ζ`, a flux of 30° a square (`landau12_plaquette`). A quark sees `ζ`, a
  lepton `ζ⁹ = −i` (`landau12_charges`). No Gaussian link field is gauge equivalent to it, so the flux quantum is a
  third of Stage 9's (`landau12_not_gaussian`).
- On Gaussian links the operator is Stage 9's on each part (`D12_gauss`).

## Stage 11: the axial charge (`Axial12.lean`)

The vector phase `i` acts the same on both halves; the axial phase `k` acts as `i` on the left and `−i` on the right.
Let each Gaussian coefficient of a `ℤ[ζ₁₂]` scalar act that way. Then `a + b·ω` multiplies the left half by itself
and the right half by `σ(a + b·ω) = a* + b*·ω`, where `σ` conjugates `i` and fixes `ω`. Since `σ(ζ) = ζ⁷`, a left
half at `ζ^q` has a right half at `ζ^(7q)`: the pattern of the Standard Model's axial charge `X`, pair by pair
(`axial_partners`).

- The gammas swap the halves, so they conjugate an axial scalar, `γ(z·ψ) = σ(z)·γψ` (`egamma_asmul`).
- With the links acting axially and gauged as before, the operator is exactly covariant up to `σ`:
  `D_U′(g·ψ) = σ(g)·D_U(ψ)` (`axial_covariant`). The massless equation is invariant.
- A bare mass breaks it: under the axial `i`, `m` would have to become `−m` (`mass_breaks`). A Higgs field
  transforming as `φ ↦ σ(g)·φ·g*` restores it through a Yukawa term (`yukawa_covariant`), and under `ζ` the Higgs
  picks up `ζ⁶`, the Higgs charge of `X` (`higgs_charge`).

## Stage 12: the doublers (`Doublers.lean`)

The lattice operator replaces a derivative by the symmetric difference `ψ(x + e_μ) − ψ(x − e_μ)`, which cannot see
a field that alternates in sign: a second particle at momentum `π`. In four dimensions there are `2⁴ = 16`.

- On the free lattice every field with `ψ(x + e_μ) = ψ(x − e_μ)` is a zero mode, so each of the 16 sign patterns
  `(−1)^(n·x)` times a constant spinor solves the equation (`free_zero`, `doubler_zero`).
- `S_μψ(x) = (−1)^(x_μ)·γ^μγ⁵·ψ(x)` commutes with the operator for every `Z12` link field (`doubling`), and swaps the
  halves (`G_flips_chirality`), so the doublers alternate in chirality.
- With axial links, `S_μ` carries a solution on `σ(U)` to one on `U` (`doubling_axial`): half the species carry `X`
  and half `−X`. The naive lattice cannot hold one chiral species, the Nielsen–Ninomiya theorem for this operator.
- The Wilson term gives the doubler with `k` momenta at `π` the mass `4k`: masses `0, 4, 8, 12, 16` for
  `1, 4, 6, 4, 1` species (`wilson_doubler`, `wilson_spectrum`). It transforms by `g` where the axial operator
  transforms by `σ(g)`, so it breaks the axial charge and keeps triality (`wilson_axial`).

## Stage 13: Ginsparg–Wilson (`GinspargWilson.lean`)

The way to remove the doublers and keep a chiral symmetry is the Ginsparg–Wilson relation
`γ⁵D + Dγ⁵ = Dγ⁵D`.

- **It is a ring identity** (`gw`, `luscher`). In any ring, if `g² = 1` and `ε² = 1`, then `D = 1 + g·ε` satisfies
  it. Lüscher's chirality `g(1 − D)` is `−ε`, an involution, and gives an exact symmetry of the action.
- The gammas are written as 4×4 Gaussian matrices on the halves, tied to Stage 6's by `halves4_gamma`, with Euclidean
  gammas `γ⁰` and `i·γᵏ`.
- In momentum space the free Wilson operator breaks chirality by exactly `2w·γ⁵` (`wilson_breaks`), but `H = γ⁵D_W`
  squares to the scalar `Σ sin² + w²` (`wilson_sq`). So the overlap `D = 1 + γ⁵·sign(H)` is exact in integers wherever
  that scalar is a perfect square (`overlap_gw`).
- At the 16 corners it is exactly `0` at `p = 0` and exactly `2` at every doubler (`overlap_doublers`): the doublers
  are lifted and the chiral symmetry is kept. Along an axis it is exact at every Pythagorean momentum
  (`overlap_axis`, with `(4, 3, 5)` checked in `overlap_345`).

## Stage 14: the index in a gauge field, 2D (`Index2D.lean`)

In a gauge field `H²` is no longer a scalar, so the overlap's square root is not exact. Its index does not need it.
The index theorem of the overlap (established, cited) says the number of left-handed minus right-handed zero modes
is half the signature of `H = γ⁵D_W`: its positive eigenvalues minus its negative ones. A signature is exact in
integers.

- **The signature is well defined** (`signature_unique`). A positive definite and a negative definite subspace
  meet only in `0`, so their dimensions add to at most the whole. That is the part of Sylvester's law the index
  needs, for any form, with no eigenvalues.
- **A certificate fixes it** (`signature_of_orthogonal`). Vectors pairwise orthogonal for `H`, with norms of nonzero
  real part: the positive ones span a positive definite subspace and the rest a negative definite one.
- `ℤ[ζ₁₂]` sits in `ℂ` with `ω = (−1 + i√3)/2` (`emb`). A norm's real part is `(m − r√3)/2`, and its sign is decided
  in integers (`re_pos`, `re_neg`).
- A 2D Dirac spinor is one tessarine: `γ⁵ = j`, `γ¹` swaps the halves as `conjJ` does, `γ²` swaps them with `∓i`.
- On the `3 × 4` torus the background has plaquette `ζ` on every square, 360° in all: one flux quantum
  (`plaq_links_one`). A field of charge `q` hops with `U^q` and sees `ζ^q` (`plaq_links`).
- **The index theorem, exactly** (`index_eq_topCharge`). For charges `q = 0, 1, 2, 3, −3, −1`, `H` has signature
  `(12 + Q, 12 − Q)` with `Q` the topological charge that field sees: `0, 1, 2, 3, −3, −1`. Each is a certificate of
  24 vectors over `ℤ[ζ₁₂]`, checked in the kernel (`Index2DData.lean`).
- **The anomaly from zero modes** (`anomaly_from_index`). The index is linear in the charge, so for Weyl fermions of
  chirality `χ`, `Σ χ·q·index(q) = Σ χ·q²·Q`: the 2D gauge anomaly coefficient.

Numerically (not proved), the index stays `qQ` up to 90° a square, and is 0 at 120° and 180°.

## Stage 15: the 4D index (`Index4D.lean`, `Index4DIndex.lean`)

In 4D the smallest torus with the right index is `2 × 3 × 2 × 3` at 60° a square, one flux quantum in each of the
planes (1, 2) and (3, 4): 144 dimensions.

- **`H = γ⁵D_W` is Hermitian for every link field** (`form_herm`). The backward hop, shifted along the torus, is the
  conjugate of the forward hop site by site, because `γ⁵(γ^μ − 1)` and `γ⁵(−γ^μ − 1)` are each other's adjoints.
- **A triangular certificate fixes the signature** (`signature_of_triangular`). If each `vⱼ` uses only the first `j`
  basis vectors and `H vⱼ` vanishes on the ones before `j`, the `vⱼ` are pairwise orthogonal. Only `H vⱼ` is computed.

- **A certificate the kernel can carry** (`signature_of_gaps`). Each row of `H` has 17 entries (`Hop_eq_row`); a
  certificate stores the rows sorted, as gaps between columns, checked once to be those of `H`, so that a row sum walks
  the vector once; vector `j` is stored up to its entry `j`, triangular by construction. Each vector is its own theorem:
  in one kernel check the cost grows far faster than the number of vectors.

**The index, exactly** (`index_4d`). A field of charge 1 has signature `(73, 71)`: index `1 = Q₁₂·Q₃₄`. Charge `−1`
also has index `+1`, so the 4D index goes as `q²·Q₁₂Q₃₄`, the shape of the 4D abelian anomaly. With the flux in the
plane (3, 4) reversed it is `−1`, and with flux in the plane (3, 4) alone it is `0`: the index needs flux in both
planes. The plaquettes are checked (`plaq_same`, `plaq_opp`, `plaq_charge11`, `plaq_one`), and each certificate, about
9 000 entries of up to 490 bits, takes a few minutes. The same single flux in the plane (1, 2) meets a vector of norm
zero at step 68 in this order, so it has no certificate of this kind; the elimination order is a choice, and the
plane (3, 4) avoids it.

**The gap** (`Gap.lean`, `Gap4D.lean`, `Gap4DIndex.lean`). If `H xⱼ` is near `N·eⱼ` for every `j`, then `H v = μ v`, read
where `v` is largest, gives `|μ|·M ≥ N − δ`, with `M` and `δ` the sizes of the `xⱼ` and of the errors. The `xⱼ` are a floating-point
inverse rounded to 16 bits, and the kernel checks them. For `H` the gap is at least `0.038` with flux in both planes and
`0.2175` with flux in one (`gap_4d`, stated for `2H`). Every Hermitian form within less than the gap keeps the index
(`index_near`).

**A non-abelian field** (`Colour4D.lean`, `NonAbelian4D.lean`). With matrix links, changing them by at most `δ_μ` in direction
`μ` moves `H` by at most `Σ δ_μ` (`formN_near`). Charges `1` and `−1` on the diagonal make an SU(2) field of index `1 + 1 = 2`,
and every field with `Σ δ_μ < 0.038` of it has index 2 too (`index_two`). `twist` is such an SU(2) field: one link is
turned by about `1/50`, two of its plaquettes at one site do not commute, and no unitary gauge transformation makes it
diagonal (`twist_not_abelian`).

## What is open

- **Flows.** `e^(θX)` is not exact over the integers. Every result is about single elements.
- **Complex components over `ε`** beyond leading terms, which need complex coefficients in the zero layer.
- **Beyond the 4D index.** Charge `−3` needs finer phases than `Z12`, and the color, isospin and gravitational anomalies need
  nonabelian or curved backgrounds.
- **The continuum limit** of the lattice operators.
- **"Exactly four square roots of `k`"**, and an embedding of the Eisenstein layer inside the tessarines
  themselves; `ℤ[ζ₁₂]` (Stage 10) holds both, beside them rather than inside.
- **The link to `CottLean`.** `CottLean`'s bicomplex integers `C(C, C)` (`Nested/Bicomplex.lean`) are this
  algebra, with their `i·j` in the role of the tessarine `j`, but no theorem connects the two yet.

The status of every claim, and the test plan, are in the [hypothesis document](hypothesis.md).
