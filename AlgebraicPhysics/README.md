# AlgebraicPhysics

An experiment beside `CottLean`. See [Experiments](../docs/experiments.md) for how experiments are laid
out.

**Start here.** Two pages walk through the results in plain terms.
[Where 3(B − L) comes from](docs/charges.md) is the charge side: the integer label behind the Standard
Model's `Z6`, derived from the matter content, anomaly cancellation and mass.
[Tessarines, spinors and spacetime](docs/tessarines.md) is the space side, the tessarine read as a spinor,
stage by stage up to lattice gauge fields, doublers and the Ginsparg–Wilson relation. The
[hypothesis document](docs/hypothesis.md) is the full statement, and this README is the status and the
file list.

## Question

Can one algebra of unquotiented pairs carry every kind of 2D motion, with a nilpotent layer for
derivatives, and serve as the state of an exact physics engine? The first open problem was the charge side
of electromagnetism: whether the ℤ₂ inside the Eisenstein ℤ₆ is the spinor sign, so that one pair
element, `T(1, 1)`, is both light-like in spacetime and the probe of color triality, and where the label
`3(B − L)` that carries it comes from. Both now have answers in Lean, from stated inputs
([Where 3(B − L) comes from](docs/charges.md)).

The full statement, with every claim labelled established, derived, hypothesis or proved, is
[`docs/hypothesis.md`](docs/hypothesis.md). The working draft is edited as a Claude doc,
<https://claude.ai/artifact/KH3QJ9eM43WJq67YdGMcUA>; `docs/hypothesis.md` is the repository's copy, merged from it
with the Lean statuses and decisions recorded here.

## Status

Last change 2026-12-16.

### Space and spacetime: the tessarine as a spinor

A single tessarine, split by `e₊ = (1 + j)/2` and `e₋ = (1 − j)/2`, is a 2-spinor `(z₊, z₋)`, and its
ratio is a direction in 3D. The stages build from that one reading up to Weyl spinors, the Clifford
relation and lattice gauge fields. [docs/tessarines.md](docs/tessarines.md) explains each one.

| stage | file | in one line |
|---|---|---|
| 1 | `Spinor.lean` | multiplying by `k` rotates a direction, by `j` boosts it, by `i` only changes its phase |
| 2 | `TwoAxes.lean` | one axis leaves no residual; two axes do, and a loop of boosts leaves the Thomas–Wigner rotation |
| 3 | `Spacetime.lean` | spinors square to light rays, which transform as events |
| 4 | `Orders.lean` | over `ε`, orders separate scale from direction; a boost by `ω` is the headlight effect |
| 5 | `Dirac.lean` | tessarine components give left- and right-handed Weyl spinors, with `j` as `γ⁵` |
| 6 | `Clifford.lean` | gammas built from tessarine operations satisfy the Clifford relation |
| 7 | `Covariance.lean` | the gammas transform as a 4-vector under every Lorentz map, up to the scale `\|det A\|²`, so the Dirac equation holds in every frame |
| 8 | `Current.lean` | the Dirac current built from the gammas is a 4-vector, never spacelike, and flows with the particle |
| 9 | `Gauge.lean` | on a lattice with `Z4` link phases, the Dirac equation is exactly gauge invariant, and a uniform magnetic field exists |
| 10 | `Lattice12.lean` | with `Z12` link phases it stays exactly gauge invariant, every charge couples through its power of one link field, and a flux of 30° a square exists |
| 11 | `Axial12.lean` | the axial charge gauges too, covariant up to the conjugation `σ`; a bare mass breaks it and a Higgs of charge `ζ⁶` restores it |
| 12 | `Doublers.lean` | the naive operator has 16 species, half with each axial charge; the Wilson term lifts them and breaks the axial charge |
| 13 | `GinspargWilson.lean` | the Ginsparg–Wilson relation is a ring identity, and the overlap is exact in integers wherever its square root is, lifting the doublers with chirality kept |
| 14 | `Index2D.lean` | the overlap index in a 2D gauge field, exactly, without the square root: in one flux quantum a field of charge `q` has index `q`, giving the 2D anomaly `Σ χ q²` |
| 15 | `Index4D.lean`, `Index4DIndex.lean` | the overlap index in a 4D gauge field, exactly: on `2 × 3 × 2 × 3` with one flux quantum in each of two planes, index `q²·Q₁₂Q₃₄` for `q = ±1`, `−1` for opposite flux and `0` for flux in one plane, 144-dimensional certificates checked in the kernel |
| 16 | `Conservation.lean` | conservation of 4-momentum holds in every frame, with an integer decay `(10, 0, 0, 0) → (5, 0, 0, ±4)`; on the lattice, translation symmetry keeps the lattice momentum (discrete Noether); the transition current is conserved in momentum space |

* **Proved (2026-12-13):** Stage 1 of space as the tessarine read as a 2-spinor `(z₊, z₋)` (Section 4,
  "Space: the tessarine as a spinor (3+1)"). Multiplying by `x` scales the direction `z₊ : z₋` by
  `ρ = x₊/x₋`, and for every tessarine the class of `t = trace²/det` is the class of `ρ`. On directions
  `i` is the identity, `j` and `k` are half turns, `a + c·k` is a rotation, `a + c·j` is a boost when
  `0 < |c| < |a|` (a boost times a half turn when `|c| > |a| > 0`), and a rotation times a boost is a
  spiral. These are single elements, not the document's flows `e^(θX)`.
* **Proved (2026-12-13):** Stage 2, a second axis. The tessarines are the axis through `0` and `∞`, and
  the round trip `A·B·A⁻¹·B⁻¹` of two of them is a scalar. Across a second axis through `±1` the round
  trip leaves a residual: a rotation for two rotations, a rotation for two boosts (Thomas–Wigner), a
  boost for a rotation and a boost. Checked for one pair of axes and specific elements.
* **Proved (2026-12-13):** Stage 3, spacetime. Events are Hermitian matrices with `det = T² − X² − Y² − Z²`
  (doubled coordinates); a map multiplies it by `|det A|²`; `ψψ†` is a light ray that transforms as an
  event; the real slice is the 2D squaring map; and `ψψ†` of a tessarine comes from `x · conjI x` and
  `x · conjIJ x`.
* **Proved (2026-12-13):** Stage 4, spinors over `ε`. A shared order is scale, invisible to the direction;
  the difference of orders puts the direction near `0` or `∞`; the light ray's components have orders
  `2·ord ψ₀`, `2·ord ψ₁`, `ord ψ₀ + ord ψ₁`. Read by leading terms, a spinor's shadow is unmoved by
  scaling, commutes with finite tessarines, and the boost with Doppler factor `ω` sends every finite
  direction to `∞` (the headlight effect). Real slice over `Zero.lean`; complex components by leading
  terms only, since `Zero.lean` has real coefficients.
* **Proved (2026-12-13):** Stage 5, the Dirac-like version. With tessarine components and entries `a + c·k`,
  one matrix acts as `A` on the left half and `A*` on the right; the halves are left- and right-handed
  Weyl spinors (`E·A* = (adj A)ᴴ·E`), `j` is `γ⁵`, `i` the vector phase and `k` the axial phase, `conjJ`
  is parity, the right-handed current is the mirror image of an event, and the mass pairing scales by
  `det A`.
* **Proved (2026-12-13):** the Clifford relation. Built only from tessarine operations,
  `γ^μ ψ = j · (Γ_μ ⋆ conjJ ψ)` with `Γ_μ = σ^μ·E`, the four gammas satisfy
  `γ^μγ^ν + γ^νγ^μ = 2η^{μν}`; `i·γ⁰γ¹γ²γ³ = −j`, so the tessarine `j` is `γ⁵`; the Dirac operator squares
  to the Minkowski form, `p̸p̸ = p·p`; `p̸ψ = mψ` forces `p·p = m²`; and `(1, −j)` is a particle at rest.
  Lorentz covariance is proved in `Covariance.lean`.
* **Proved (2026-12-13):** Lorentz covariance of the gammas. With `adj A ⋆` as the exact inverse of
  `S = A ⋆` (their product multiplies by the tessarine `det A`), `S` carries the gamma of `H·E` to the gamma
  of `A·H·A†·E`; the Dirac operator is `p̸ = H(p)·E` with `H(p)` the event of `p`, so `S·p̸·S̃ = q̸`
  whenever `A` carries the event of `p` to that of `q`: the gammas transform as a 4-vector, with the scale
  `|det A|²`. Checked concretely for the quarter turn `1 + k` and the boost `2 + j`.
  The Dirac equation therefore holds in every frame: if `p̸ψ = mψ` and `A`, with an integer determinant `d`,
  carries the event of `p` to that of `q`, then `q̸(Sψ) = (d·m)(Sψ)`. Boosting the particle at rest
  `(1, −j)` by `2 + j` gives an integer solution with energy 5, momentum 4 and mass 3.
* **Proved (2026-12-13):** the Dirac current is a 4-vector. Defined by the gammas alone,
  `ψ̄γ^μψ = tr(σ̄^μ·J(ψ))` with `J(ψ) = L·L† + R*·R*†`, the sum of the left half's light ray and the
  conjugated right half's; under a spinor map `J(Sψ) = A·J(ψ)·A†`, so the current moves as an event;
  `det J = |L₀R₁* − L₁R₀*|² ≥ 0`, never spacelike. The particle at rest has `J = event(2, 0, 0, 0)`, and
  boosted by `2 + j`, `J = event(10, 0, 0, 8)`, flowing along `Z` at `4/5`, the particle's speed.
* **Proved (2026-12-13):** coupling the Dirac equation, for `Z4`. On the lattice `ℤ⁴`, with a tessarine
  spinor at each site and a Gaussian unit on each link, the lattice Dirac operator
  `(D_U ψ)(x) = Σ_μ γ^μ (U_μ(x)·ψ(x + e_μ) − U_μ(x − e_μ)*·ψ(x − e_μ))` is exactly gauge invariant, with or
  without mass, because every `γ^μ` commutes with the vector phase `i`; plaquettes are gauge invariant, the
  field strength as the residual of the smallest round trip; and the Landau field `U₂(x) = i^(x₁)` has
  plaquette `i` everywhere, a uniform magnetic field that is not pure gauge. `Z12` is Stage 10.
* **Proved (2026-12-13):** `Z12` link phases. A spinor over `ℤ[ζ₁₂]` is a pair `ψ₀ + ψ₁·ω` of tessarine
  spinors, the gammas commute with every scalar, and the operator is exactly gauge invariant with and without
  mass. A field of charge `q` hops with `U^q` and transforms by `g^q`, so quarks and leptons sit on one link
  field; plaquettes are gauge invariant and a field of charge `q` sees their `q`-th power. `U₂(x) = ζ^(x₁)`
  has plaquette `ζ`, a flux of 30° a square that no Gaussian link field reaches even up to `Z12` gauge. On
  Gaussian links the operator is Stage 9's on each part.
* **Proved (2026-12-13):** the axial charge. Each Gaussian coefficient acts as `c` on the left half and `c*`
  on the right, so `a + b·ω` acts by itself on the left and by `σ(a + b·ω) = a* + b*·ω` on the right;
  `σ(ζ) = ζ⁷` gives `X`'s pattern on every Dirac pair. The gammas conjugate by `σ`, and with axial links
  `D_U′(g·ψ) = σ(g)·D_U(ψ)` exactly. A bare mass breaks it; a Higgs with `φ ↦ σ(g)·φ·g*` restores it
  through a Yukawa term, and picks up `ζ⁶` under `ζ`.
* **Proved (2026-12-13):** the doublers. The free operator has 16 zero modes `(−1)^(n·x)·u`. The doubling
  symmetry `S_μψ(x) = (−1)^(x_μ)·γ^μγ⁵·ψ(x)` commutes with the operator for every `Z12` link field and swaps
  the halves; with axial links it carries `σ(U)` to `U`, so half the species carry `X` and half `−X`
  (Nielsen–Ninomiya for this operator). The Wilson term gives masses `4k` (`0, 4, 8, 12, 16` for
  `1, 4, 6, 4, 1` species), transforming by `g` where the axial operator transforms by `σ(g)`: it breaks the
  axial charge and keeps triality.
* **Proved (2026-12-13):** Ginsparg–Wilson. `γ⁵D + Dγ⁵ = Dγ⁵D` holds for `D = 1 + g·ε` in any ring with
  `g² = ε² = 1`, with Lüscher's chirality `−ε`. The free Wilson operator in momentum space has
  `(γ⁵D_W)² = Σ sin² + w²`, a scalar, so the overlap is exact in integers wherever that is a perfect square:
  `0` at `p = 0` and `2` at every doubler, and exact at every Pythagorean momentum along an axis. The
  continuum limit is open.
* **Proved (2026-12-13):** the overlap index in a 2D gauge field, exactly. By the overlap index theorem (cited)
  the index is half the signature of `H = γ⁵D_W`. The signature is unique for any form, and a basis pairwise
  orthogonal for `H` fixes it; signs of `m − r√3` are decided in integers. On the `3 × 4` torus with plaquette
  `ζ` everywhere, one flux quantum, a field of charge `q = 0, 1, 2, 3, −3, −1` has signature `(12 + Q, 12 − Q)`
  with `Q = q`, from 24-vector certificates checked in the kernel. So `Σ χ·q·index(q) = Σ χ·q²·Q`, the 2D gauge
  anomaly from zero modes. Numerically the index fails beyond 90° a square.
* **Proved (2026-12-13):** the overlap index in a 4D gauge field, exactly. `H = γ⁵D_W` is Hermitian for every link
  field, and a triangular certificate (each `vⱼ` on the first `j` basis vectors, `H vⱼ` zero before `j`) fixes the
  signature. On `2 × 3 × 2 × 3` at 60° a square, one flux quantum in each of the planes (1, 2) and (3, 4), a field of
  charge 1 has signature `(73, 71)`, index `1 = Q₁₂·Q₃₄`; charge `−1` also `+1`, the `q²` of the 4D anomaly; opposite
  flux `−1`; flux in one plane only `0`, so the index needs both planes. Each is a 144-vector certificate over `ℤ[ζ₁₂]` checked in the kernel, one theorem per vector, a few
  minutes each.
* **Open:** flows `e^(θX)` (not exact over the integers), and complex components over `ε` beyond leading
  terms.

### Motion classes

* **Proved:** the motion class `t = trace²/det`, kept as the pair `(trace², det)`, does not change when
  the pair is scaled. The tessarines act on complex pairs along one axis, so every square root of `k` is
  a quarter turn on points, though it grows on pairs.

### The zero layer

* **Proved:** the zero layer with one free `ε` and `ω = 1/ε`. A multiplied exact zero is held as `ε`,
  every value has an inverse, and the document's table and rules hold. Distributivity needs none of
  `b`, `c`, `b + c` to be an exact zero, which is stronger than the document first said. Values are
  ranked by order, the power of `ε`: orders add under multiplication and the lower order wins in a sum.
  `0/0` is a ratio of coefficients, `(a·0)/(b·0) = a/b`.
* **Decided (2026-12-12):** one `ε` and plain orders. The document's `⊥ = ε₁/ε₂` is dropped, since nothing
  produces a second, independent `ε`, and higher derivatives come from higher orders of the one `ε`.
  A quarter turn changes direction, not order.

### The charge side: hypothesis H1′

* **Proved:** all three steps of hypothesis H1′ as consistency checks, not derivations. On the Standard
  Model table, `3(B − L)` is triality mod 3 and fermion parity mod 2 on every field. On pairs, a full
  turn is `−1` under the spinor law and `+1` under the vector law. The Eisenstein cube `1³` is the same
  map on pairs as the spinor full turn, for the separate-channels embedding.

### The charge side: where 3(B − L) comes from

[docs/charges.md](docs/charges.md) explains the chain step by step.

* **Proved (2026-12-13):** charges over `Z12` (`Charge12.lean`). `ℤ[ζ₁₂]` holds the Gaussian `Z4` and the
  Eisenstein `Z6`, meeting in `±1`; `ζ = −i·ω` has `ζ² = T(1, 1)`, `ζ³ = i`, `ζ⁴ = ω`, `ζ⁶ = −1`. Asking
  for fermion parity as the sixth power and triality as the fourth, the only vector-like charge is
  `3(B − L)` and the only axial one is `X = 5(B − L) − 4Y`. The field's unit `ζ^(3(B − L))` squares to its
  H1′ unit and cubes to the vector phase `i` on every fermion.
* **Proved (2026-12-13):** anomaly cancellation gives the span (`Anomaly.lean`). On one generation with
  `ν_R`, no charge values input, the linear anomaly conditions hold exactly on the integer lattice of `6Y`
  and `T = (3(B − L) − 6Y)/3`, and the nonlinear ones on all of it. Its vector-like direction is
  `3(B − L)`, lepton `−3` times quark from isospin², the `3` the number of colors; its Majorana direction
  is `6Y`. With `N` colors, parity and `N`-ality split `Z_{2N}` exactly for odd `N`, giving the Eisenstein
  `Z6` at `N = 3`.
* **Proved (2026-12-13):** mass makes the charge vector-like (`VectorLike.lean`). The gammas conjugate a
  tessarine by `conjJ`; every tessarine is a symmetry of the massless equation, and only the Gaussian ones,
  the same on both halves, of the massive one. Triality's `ω` is vector-like in any case, and on the lattice
  vector-like is Higgs-neutral is a multiple of `3(B − L)`.
* **Input, not result:** the matter content, anomaly cancellation, and that the charge is exact on massive
  fermions.

### Open

* **Open:** leptons (charge −3) and the nonabelian and gravitational anomalies on
  the lattice, and the matter content. An Eisenstein embedding inside the tessarines themselves; `ℤ[ζ₁₂]` holds both beside them.
  "Exactly four square roots of `k`". Zeros that keep their order through a
  cancellation. Endpoints as shadows (the sign of the leading coefficient). Every engine prototype. The
  test plan is Section 11 of the hypothesis.

### Bell correlations

* **Proved (2026-12-16):** `Bell.lean`, the mathematics behind the note [docs/bell-correlations.md](docs/bell-correlations.md).
  A correlation that is linear in each setting direction, is `−1` at equal settings and is at most `1` in size is
  `−cos(a − b)`; the singlet has that correlation and reaches `S = −2√2`. `S² = 4 − [A, A'][B, B']`, so a violation
  needs both sides not to commute. No-signaling alone allows `S = 4`. Any two events share an event at zero interval
  from both, so a transitive relation that holds across every zero interval holds between all events: zero interval
  cannot be what links the two sides.
* **Proved (2026-12-16):** the note's "probability bond" as a map. Carried from one side through the source, a spin comes
  out flipped, and the singlet's mean is half the trace of the closed path; each half alone is completely random. Two
  settings multiply to `cos(a − b)`, which the trace keeps, and a bivector of size `sin(a − b)`, which it drops and which
  is the part that does not commute. The dropped part sets the violation: in the singlet the mean of `S²` is
  `4 − 4 sin(a − a') sin(b − b')`, at most `8`.
* **Proved (2026-12-16):** the bond along paths that turn the halves, as gravity does. Turned by `g` and `h` in the plane
  of the settings, the singlet's correlation is `−cos(a − b − (g − h))`; turning one setting by the difference gives the
  flat correlation back, and neither side sees the turns alone.
* **Proved (2026-12-16):** how a record weakens the violation. If the environment carries off a record of one half along
  one direction, of fullness `D = sin t`, the largest `S²` left for settings in a plane through that direction is
  `8 − 4D²`, and it is reached. So the local bound is broken until the record is complete, with no threshold. Noise in
  every direction at once has one: the violation stops when `1/√2` of the correlation is left.
* **Open:** the turns `g` and `h` from a metric, and turns out of the plane of the settings; a record along one
  direction with settings out of its plane.

## From CottLean

**Imports:** the pair `T` and its named values (`T.Basic`), `⊗` and `qtimes` (`T.Quadratic`), `scale`
(`T.Fraction`) and the spin cover `rot` (`T.Spin`). `MotionClass` uses Mathlib's `GaussianInt`
directly; it does not yet link its tessarines to `CottLean`'s bicomplex `CC`.

**Where it departs:** the zero layer (`Zero.lean`). Here `ε` is free and invertible, `ω = 1/ε`, a
multiplied exact zero is `ε`, and a ratio of zeros is a ratio of coefficients, `0/0 = 1` among them.
In `CottLean`'s `Q`, `ε = 0/1` has no inverse and `0/0` absorbs. That
departure is the reason this is an experiment: it is formalized here, in this namespace, and never in
`CottLean`. `Zero.lean` imports nothing from `CottLean`; its `ε` is closest to the atom IR's `0^1`,
whose power pass already gives `0^1 · 0^(−1) = 1`.

## Files

| file | contents |
|---|---|
| `Triality.lean` | the Eisenstein product and the triality `p + q mod 3`, a homomorphism of `⊕` and of that product; the light-like probe |
| `Center.lean` | the Eisenstein units as a cyclic ℤ₆ generated by `1`, with the Standard Model's center assignment recorded as data, not derived |
| `Vertex.lean` | vertices whose legs carry a proof of ℤ₆ neutrality, closed under gluing; the center alone is weaker than full hypercharge |
| `SpinSign.lean` | H1′ Step 3: the isospin sign is not fermion parity (`u_R`, `d_R`, `e_R`, `ν_R` and the Higgs break it), while `3(B − L)` is triality mod 3 and fermion parity mod 2 on every field; on pairs, the unit `1^(3(B − L))` squares to `ω^t` and cubes to `_0` exactly for fermions. Input checked for consistency, not derived |
| `FullTurn.lean` | H1′ Steps 1 and 2: a full turn under the spinor law `x ↦ r ⊗ x` gives `−x`, and under the vector law `v ↦ (r ⊗ r) ⊗ v` gives `v`, and on points both are the identity; four quarter turns give `−4·x` and `16·v`; `−1` is one map in every product channel, so `1³` is the spinor full turn on pairs |
| `MotionClass.lean` | `(trace², det)` kept as a pair, whose class (hole, null cone, elliptic, parabolic, hyperbolic, loxodromic) does not change under any nonzero scaling and matches the ranges of `t` on real matrices; the tessarines on complex pairs form one commuting family fixing `±1`; every square root of a nonzero multiple of `j` is a quarter turn on points (`t = 2`); `2 + i + k` is loxodromic |
| `Zero.lean` | the zero layer: values are rational functions in a free `ε`, `ω = 1/ε`; addition is exact, and multiplication and division hold an exact zero as `ε`; the document's table, `(a·0)/0 = a`, `0·0 = ε²`, `1/(1/0) = ε`, every value invertible, `(a·0)/(b·0) = a/b`; distributivity when no exact zero is multiplied, and not with an exact-zero summand; a cancellation between residuals forgets its order; orders (powers of `ε`) add under multiplication and the lower wins in a sum, so `ε² + ε³` has order 2 |
| `Spinor.lean` | the tessarine as a 2-spinor: the split `(x₊, x₋)` is multiplicative and injective; multiplying by `x` scales the direction by `x₊/x₋`; for every tessarine the class on points is the class of that multiplier (`classify_mat`); Gaussian scalars (`i`) move no direction, `j` and `k` are half turns, `a + c·k` (`c ≠ 0`) is elliptic, `a + c·j` is hyperbolic for `0 < |c| < |a|` and loxodromic for `0 < |a| < |c|`, and a rotation times a boost is loxodromic |
| `TwoAxes.lean` | a second axis: tessarines act on spinors as `diag(x₊, x₋)`, one axis through `0` and `∞`, so their round trip `A·B·adj A·adj B` is a scalar; across the axis through `±1` (`[1 i; i 1]`, `[2 1; 1 2]`) two quarter turns leave a turn by 120° (`t = 1`), two boosts leave the Thomas–Wigner rotation (`t = 196/81`), and a rotation and a boost leave a boost (`t = 64/9`) |
| `Spacetime.lean` | events `[T + Z, X − iY; X + iY, T − Z]` (doubled coordinates) with `det = T² − X² − Y² − Z²`; `A·H·A†` keeps them Hermitian and multiplies `det` by `|det A|²`; `ψψ†` is Hermitian, null and equivariant, with `T² = X² + Y² + Z²`; real spinors give the 2D squaring map; the three tessarine conjugations, and `ψψ†` from `x · conjI x` and `x · conjIJ x`; `1 + k` and `2 + j` on events |
| `Orders.lean` | spinors whose components carry orders of `ε`: on the real slice over `Zero.lean`'s values, scaling shifts both orders and keeps the direction's order `ord ψ₀ − ord ψ₁`, which is the order of `ψ₀/ψ₁`, and the light ray's orders; by leading terms `c·εⁿ` with Gaussian `c`, the shadow (`0`, `∞` or `c₀ : c₁`) is unmoved by scaling, commutes with finite tessarines, and the boost `diag(ω, 1)` sends every finite direction to `∞` |
| `Dirac.lean` | tessarine spinors (eight integers) under matrices with entries `a + c·k`: `A` on the left half, `A*` on the right; `E·A* = (adj A)ᴴ·E`, so the halves are left- and right-handed Weyl spinors; `j` as `γ⁵` with projectors `1 ± j`; `i` the vector and `k` the axial phase; `conjJ` as parity; the currents, the mirror `adj` on events, and the mass pairing scaling by `det A` |
| `Clifford.lean` | gammas from tessarine operations, `γ^μ ψ = j · (Γ_μ ⋆ conjJ ψ)` with `Γ_μ = σ^μ·E`; the Clifford relation `γ^μγ^ν + γ^νγ^μ = 2η^{μν}` for all sixteen pairs; `i·γ⁰γ¹γ²γ³ = −j`; `j` anticommutes with every `γ^μ`; `p̸ = Σ p_μ γ^μ` with `p̸p̸ = p·p`; the mass shell from `p̸ψ = mψ`; the rest solution `(1, −j)` |
| `Covariance.lean` | Lorentz covariance of the gammas: `adj A ⋆` as the exact inverse of `A ⋆`; `S` carries the gamma of `H·E` to that of `A·H·A†·E`; `p̸ = H(p)·E`; `S·p̸·S̃ = q̸` when `A·H(p)·A† = H(q)`; the quarter turn and the boost on `p̸`; `dirac_frame`, the Dirac equation in every frame; `moving_particle`, energy 5, momentum 4, mass 3 |
| `Current.lean` | the Dirac current: `J(ψ) = L·L† + R*·R*†`; `ψ̄γ^μψ = tr(σ̄^μ·J(ψ))` from the gammas; `J(Sψ) = A·J(ψ)·A†`; `det J = \|L₀R₁* − L₁R₀*\|²`, never spacelike; the current of the particle at rest and of the moving particle |
| `Gauge.lean` | the lattice Dirac operator with Gaussian link phases (`Z4`); `gamma_cs`, the gammas commute with the vector phase; `gauge_covariant` and `dirac_gauge`, exact gauge invariance with and without mass; `plaquette_gauge`; `landau_plaquette`, a uniform field with plaquette `i`; `landau_not_pure_gauge` |
| `Charge12.lean` | `ℤ[ζ₁₂]` as Eisenstein integers over the Gaussian ones, with `gauss` and `ofT` multiplicative; `zeta_order`, `zeta_powers`, `z4_inter_z6`, `z12_eq_z4_mul_z6`; the search over `α·3(B − L) + β·6Y` mod 12: `z12_vector` (only `3(B − L)`) and `z12_axial` (only `X`), `z12_axial_yukawa`; the units `unit12_sq`, `unit12_cube`, `unit12_four_six` |
| `Lattice12.lean` | `ℤ[ζ₁₂]` as a commutative ring with conjugation; spinors `ψ₀ + ψ₁·ω` (`ES`), `egamma_esmul`; `gauge_covariant12`, `dirac_gauge12`; `charge_covariant`, one link field for every charge; `plaquette_gauge12`, `plaquette_pow`; `landau12_plaquette`, `landau12_charges`, `landau12_not_gaussian`; `D12_gauss` |
| `Axial12.lean` | the conjugation `σ` fixing `ω`, `sig_zeta_pow`, `axial_partners`; the axial action `asmul`, `egamma_asmul`; `axial_covariant`, `charge_axial`; `mass_breaks`, `yukawa_covariant`, `higgs_charge` |
| `Doublers.lean` | `γ^μγ⁵` and `gamma_G`; `free_zero`, `doubler_zero`, `phase_unit`; `doubling` and `doubling_axial`; `G_flips_chirality`; the Wilson term, `wilson_doubler`, `wilson_spectrum`, `wilson_gauge`, `wilson_axial`; `sig_split` |
| `GinspargWilson.lean` | `gw_scaled`, `gw`, `luscher` as ring identities; 4×4 gammas `gm`, `g5`, tied by `halves4_gamma`, `halves4_j`; Euclidean `gE`; `K_sq`, `wilson_breaks`, `wilson_sq`; `overlap_gw`, `overlap_doublers`, `overlap_axis`, `overlap_345` |
| `Anomaly.lean` | charges `Ch` on one generation and the six anomalies; `lattice_iff`, `lattice_nonlinear`, `anomalyFree_iff`; `vector_auto`, `vector_iff`, `vector_bl`; `majorana_hypercharge`, `yukawa_lattice`; `colors`, `split_odd`, `eisenstein_three`; `z12_vector_lattice`, `z12_axial_lattice` |
| `VectorLike.lean` | `gammaM_smul`, the gammas conjugate a tessarine by `conjJ`; `massless_symmetry`; `massive_symmetry_iff`, `k_flips_mass`, `same_on_halves`; `omega_vector`; `higgs_neutral_iff` |
| `Index2D.lean` | `Signature`, `pos_add_neg_le`, `signature_unique`, `signature_of_orthogonal`; `emb : ℤ[ζ₁₂] →+* ℂ`, `emb_star`, `emb_re`, `posTest_sound`, `re_pos`, `re_neg`; the 2D `Hop`, `Hc`, `form`, `form_emb`; `plaq_links_one`, `plaq_links`; `signature_of_cert`, `IndexIs`, `index_unique`, `index0` to `index11`, `index_eq_topCharge`, `index_linear`, `anomaly_from_index` |
| `Index2DData.lean` | the six 2D signature certificates, generated data checked in `Index2D.lean` |
| `Index4D.lean` | the 4D `Hop`, `gam_add`, `gam_smul`, `shift`; `form_split`, `bw_fw_point`, `bw_fw`, `dg_herm`, `form_herm`; `signature_of_triangular`; `emb_gam`, `emb_Hop`, `form_emb`, `Hc_emb`; `Hop_eq_row`, `Hop_vecOf`; the gap certificate `rsg`, `rsg_toAbs`, `chkVec`, `signature_of_gaps`, `index_of_gaps`; the `2 × 3 × 2 × 3` torus, `links`, `plaq_same`, `plaq_opp`, `plaq_charge11`, `plaq_one` |
| `Index4DQ1.lean`, `Index4DQ11.lean`, `Index4DOpp.lean`, `Index4DOne.lean` | the four 4D certificates, generated data with one kernel-checked theorem per vector, and their `index` |
| `Index4DIndex.lean` | `index_4d`: index 1 for charge 1, `+1` for charge `−1`, `−1` for opposite flux, `0` for flux in one plane |
| `../tools/IndexRows.lean` | not in the library: writes the gap rows of the four 4D certificates; their vectors come from `certgen/Tri4.java` in [lattice-exact](https://github.com/sibarum/lattice-exact), which regenerates all four byte for byte |
| `Conservation.lean` | `ev`, `ev_sum`, `ev_injective`; `frame_sum`, `balance_every_frame`, `conserved_every_frame`, `invariant_mass`; the decay `decay_rest`, `decay_boosted`, `decay_masses`; on the torus of `Index4D.lean`, `trans`, `up_up`, `dn_up_comm`, `Hop_trans`, `Hop_trans_const`, `Hop_smul`, `momentum_kept`, `eigen_trans`, `wave_trans`, `wave_kept`; `dinner_slash`, `continuity` |
| `Bell.lean` | the mathematics behind `docs/bell-correlations.md`: `cosine_of_linear`, `line_not_linear`; `chsh_sq`, `chsh_sq_of_commute`; `joint`, `no_signal_right`, `no_signal_left`, `box_nonneg`, `box_chsh`; the singlet, `singlet_corr`, `singlet_joint`, `singlet_chsh`; `bond`, `bond_flip`, `mean_path`, `half_left`, `half_right`; `turn`, `turn_sq`, `spin_mul`, `spin_comm`, `singlet_chsh_sq`, `singlet_chsh_sq_le`; `carry`, `carry_spin`, `carry_add`, `carry_path`, `carried`, `carried_eq`, `carried_same`, `carried_len`, `carried_corr`, `carried_realign`, `carried_left`, `carried_right`, `carried_flat_iff`; `mark`, `mark_le`, `mark_reach`, `recorded`, `recordedMean`, `recorded_len`, `recorded_corr`, `recordedS`, `recorded_chsh_le`, `recorded_chsh_reach`, `recorded_no_threshold`, `noise_threshold`; `back_to_back`, `null_bridge`, `pinch_total` |
| `docs/charges.md` | where `3(B − L)` comes from, step by step: `Z12`, anomaly cancellation, mass, the chain and its inputs |
| `docs/tessarines.md` | the tessarine work explained stage by stage: the split, rotations and boosts, two axes, light rays and events, orders and shadows, Weyl spinors, the Clifford relation, its covariance, the Dirac current, the lattice gauge coupling with `Z4` and `Z12` phases, the axial charge, the doublers and Ginsparg–Wilson, with each stage's theorems |
| `docs/hypothesis.md` | the hypothesis document: purpose, representation, motion classes, unit algebra, engine design, the electromagnetism problem and the test plan |
| `docs/bell-correlations.md` | a working note, interpretation rather than results: Bell correlations as a probability bond, a property of the whole setup, mapped onto standard terms, with the experiments, the neighbouring interpretations and the open questions |

## Building

```
lake build AlgebraicPhysics
```

`lake build` builds it too, as a default target. `lake env lean AxiomCheck.lean` checks its axioms.
