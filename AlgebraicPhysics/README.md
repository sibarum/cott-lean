# AlgebraicPhysics

An experiment beside `CottLean`. See [Experiments](../docs/experiments.md) for how experiments are laid
out.

**Start here.** Two pages walk through the results in plain terms.
[Where 3(B − L) comes from](docs/charges.md) is the charge side: the integer label behind the Standard
Model's `Z6`, derived from the matter content, anomaly cancellation and mass.
[Tessarines, spinors and spacetime](docs/tessarines.md) is the space side, the tessarine read as a spinor,
stage by stage up to lattice gauge fields, doublers and the Ginsparg–Wilson relation. The
[hypothesis document](docs/hypothesis.md) is the full statement, and this README is the status and the
file list. [The physics map](docs/physics-map.html), one page to open in a browser, shows every piece that
matches known physics so far, with its status and theorems, and runs four of the mechanisms in exact integers.
[The step is units; particles are readings](docs/units-and-readings.md) reframes the particle sketch on the
Clifford machine's pattern: dynamics from the ring's units only, particles as the quotients those units carry along.
[The baseline](docs/baseline.md) is the current direction: known physics on qubits, as a ladder of quantum cellular
automata from the free Dirac walk to gauge fields, each rung proved, run exactly and compared with its reference at
the same size, before the project's own algebra is asked to account for it. It is paused at rung 1 (2026-12-19):
rungs 3 and 4 are open research problems, and rung 1 already has a correct step to test the algebra against. That
test is now the direction (below, and in the reframe note's ledger).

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

Last change 2026-12-31.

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
| 17 | `Particles.lean` | a particle's energy-momentum is two null spinor halves and its mass their coupling; the field turns both by an exact Cayley pair that keeps the mass; a source's field needs no retardation choice; its action is the Lorentz force with the right signs; a meeting is a mirror that keeps masses and gives Compton backscatter; electric charge is `3(B − L)` and the lattice charge `T` |
| 18 | `Reading.lean` | the tessarines are a commutative ring; reading one half is a ring map to the Gaussian integers whose kernel is the other half; a field hides nothing; every reading kills commutators, and anticommuting units have no reading unless `2 = 0` |
| 19 | `Occupancy.lean` | a site that sums its fermions' types annihilates hydrogen, since hydrogen is neutral in every charge the type carries; with one fermion per site, annihilating exactly particle with antiparticle, hydrogen is stable and partial annihilation such as `π⁻ p → n γ` emerges |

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
* **Proved (2026-12-26):** a spectral gap for those four fields. Vectors `xⱼ` with `H xⱼ` near `N·eⱼ`, a rounded inverse,
  bound every eigenvalue away from zero (`eigen_gap`); 144 columns a field are checked in the kernel. No eigenvalue of
  `H` is nearer to zero than `0.038` with flux in both planes, `0.2175` with flux in one (`gap_4d`, stated for `2H`); in floating
  point the gaps are `0.0821` and `0.4561`. A Hermitian form within less than the gap has the same signature
  (`signature_stable`, `index_near`).
* **Proved (2026-12-26):** a nonzero index for a non-abelian field. With matrix links, changing them by at most `δ_μ` in
  direction `μ` moves `H` by at most `Σ δ_μ` (`formN_near`, stated for `2H`). So every field within `Σ δ_μ < 0.038` of charges `1` and
  `−1` on the diagonal of SU(2) has index `2` (`index_two`). One such SU(2) field, `twist`, has two plaquettes at one site
  that do not commute (`twist_not_commute`), and no unitary gauge transformation makes it diagonal
  (`twist_not_abelian`).
* **Open:** the index of a non-abelian field far from any abelian one, and SU(3), which needs the gap of the field with no
  flux.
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

### The derivative layer

* **Proved (2026-12-17):** the `ε` coefficient is the derivative (`Derivative.lean`), for polynomials over `ℚ` with `ε`
  free, so nothing is truncated. `f(x + ε)` is Taylor's expansion in `ε`, whose coefficients its value determines
  (`taylor_ε`, `taylor_unique`), and `n!` times the one at `εⁿ` is the `n`th derivative (`coeff_factorial`).
* **Proved (2026-12-17):** an orbit carries its own tangent map. `n` steps of `f` from `x + ε` move at the product of the
  slopes passed (`orbit_near`). For the kicked step `p′ = p + f(θ)`, `θ′ = θ + p′`, they move by the product of the
  steps' Jacobians (`kick_orbit_near`), whose determinant is `1` after any number of steps (`tangent_det`).
* **Proved (2026-12-17):** the held zero is not a derivative. It always moves at rate `+1`, so `a·(1 − x)` at `x = 1`
  becomes `+aε` where the derivative is `−a` (`held_wrong_rate`). The shift `x + ε` has to be written. Once it is, no
  polynomial but `0` is an exact zero there, so nothing is held and the product is the field's (`value_ne_zero`,
  `mul_eq`).
* **Open:** quotients of polynomials, and kicks that are not polynomials, the pendulum's sine among them.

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

### Tessarines and a null pair: Cl(4,1)

* **Proved (2026-12-21):** the conformal algebra (`Conformal.lean`, [note](docs/conformal.md)), from Cl(4,1)'s
  fifteen generator relations in any ring, with the Clifford algebra as a nontrivial model. The tessarines sit
  inside as `i = e₁e₂e₃e₊e₋` (central), `j = e₊e₋`, `k = e₁e₂e₃`, and `Tess` maps in as a ring map. `j` is the null
  pair's commutator over four and the halves `(1 ± j)/2` are its products, `−n̄n/4` and `−nn̄/4`; the nulls carry
  one half to the other, so tessarines plus the null pair are the 2 × 2 complex matrices, and space's rotors commute
  with all of it. Points `p/q` are `q²n̄ + 2qp + |p|²n`, null, comparing by `−4|rp − qs|²`; translation is the
  unquotiented pair sum and dilation by `b/a` is `(a + b) + (a − b)j`. With `γ⁰ = e₊`, `γᵏ = eₖe₊`,
  `iγ⁰γ¹γ²γ³ = −j`, `Clifford.lean`'s sign: `j` is the chirality again.
* **Derived:** the tessarine layer is the part fixing the origin and infinity; the null pair is the second axis
  that `TwoAxes.lean` found missing.
* **Proved (2026-12-21), plan step M0.1:** the integer forms (`ConformalOrder.lean`). The 8-dimensional piece as
  `Cq`, `a + bj + ue₊ + ve₋` over ℤ[i], whose product is the geometric product in every ring with Cl(4,1)'s
  relations (`toCGA_mul`). Its matrix map is injective and multiplicative with image `O` (diagonal and
  off-diagonal entries each agree mod 2); the null-pair coordinates `a + bj + cn + dn̄` are a subring whose
  matrices are `R` (off-diagonal even), and `2M ⊂ R ⊂ O ⊂ M`. The research plan is in the
  [note](docs/conformal.md).
* **Proved (2026-12-21), plan step M0.2:** the operations (`ConformalCatalogue.lean`). Cl(4,1)'s grade involution,
  reversion and Clifford conjugation are, on the tessarines, `conjI`, `conjJ` and `conjIJ`; the adjugate gives
  `x · adj x = det x` with `det = a² − b² + 4cd`; every trace is even, so `R` and `O` have no idempotent but `0` and `1`,
  while the Gaussian matrices do.

### Under space: ℤ[ζ₁₂] seen twice

The working picture: a cellular automaton runs on the whole rank-4 lattice `ℤ[ζ₁₂]`, and physical space is its view
through `ζ`, a dodecagonal quasicrystal cut from it by a window in the second view, through `ζ ↦ ζ⁵`.

* **Proved (2026-12-17):** the second view (`Perp12.lean`). `σ₅ : ζ ↦ ζ⁵` is `a + b·ω ↦ a + b·ω²`, fixing the
  Gaussian part; it is multiplicative and its own inverse. With `Axial12.lean`'s `σ₇ : ζ ↦ ζ⁷` it composes to complex
  conjugation, so the axial charge reads one conjugation and space the other. The norm `N(x) = |x|²·|σ₅x|²` is a
  multiplicative integer with `4·N = (2s − t − 2r)² + 3(t − 2r)²`, and `N(x) ≥ 1` for `x ≠ 0` (by descent, `√3`
  irrational): no point is small in both views. `u = 2 + √3`, `√3 = ζ − ζ⁵`, is a unit that is no root of unity,
  with `σ₅(u) = u⁻¹`; multiplying by it scales `|x|²` by `u²` and `|σ₅x|²` by `u⁻²` exactly, so it keeps a point in
  the window and moves it far off: the candidate for a bond light makes.
* **Proved (2026-12-17):** the window (`Window12.lean`). Every size squared is a pair of integers `m + n·√3`, the
  second view having `m − n·√3`, and inflation is `(m, n) ↦ (7m + 12n, 4m + 7n)`, all in the integers. The order
  takes `√3` as a number in one named place. Both sizes are positive off `0` with product `N`; `u` multiplies the
  physical one by `7 + 4√3` and the perpendicular one by `7 − 4√3`, so every power of `u` keeps the window
  `|σ₅x|² ≤ c` while `|uᵏx|² ≥ (1 + 12k)·|x|²`. Within any physical size the window holds finitely many points:
  the view is discrete, a quasicrystal and not a smear.
* **Proved and run (2026-12-19):** a walk on these sites (`Z12Walk.lean`, `tools/Z12WalkBench.java`). A hop along
  the unit `d` projects the spin with `[1, d̄; d, 1]`, so the spin axis is the hop direction and sites and amplitudes
  share the ring; the hop is twice a unitary (`hop_inv`). It moves in the view its amplitudes are read in, as a
  2 + 1D Weyl particle, and at first order not at all in the perpendicular view (`firstOrder_views`; numerically
  `ε ∝ k′³`). Pairing orthogonal hops makes it isotropic to relative order `k⁴`. The doublers are zero lines in the
  four-dimensional zone, most of them moving in the perpendicular view too. The view is a plane, so the dimension
  question stands.
* **Proved and run (2026-12-20):** the Galois-twisted hop (`TwistWalk.lean`, `tools/TwistWalkBench.java`). The
  operators are `ψ ↦ a·ψ + b·σ₅(ψ)`, multiplication plus a ring automorphism, as rung 1's flip. Read through
  `(σ₁ψ, σ₅ψ)`, they hold three anticommuting reflections `T(√3, 0)`, `T(0, 1)`, `T(0, √−3)` (`clifford_triple`), so a
  hop's spin axis can leave the plane. The twist by complex conjugation, `Z12Walk`'s, cannot do this (`star_anticomm`).
  Six twisted hops give a velocity of rank 3. It is isotropic at first order only from scale 12, and every isotropic
  choice leaves the fourth momentum direction, `√3·ζᵐ`, as an exactly flat line of zeros: a continuum of massless
  species. Quotienting that line leaves nodal lines in the 3D zone. So the twist gives a third axis but not a
  3 + 1D Weyl particle. The candidates are a four-component spinor with the fourth direction gapped (domain-wall
  style), or rank-3 sites.
* **Open:** that the view is also relatively dense (no arbitrarily large holes) and its 12-fold symmetry; the
  automaton's rule; showing the projection hides signalling, which vexelray-sim-quantum's `Audit` would test.

### Defects as particles

`Defects.lean` (2026-12-30) takes the three conditions the
[gravity and scale note](https://sibarum.github.io/research/gravity-scale-and-the-strong-force.html) sets for a
defect, a loop that does not close, to count as a particle. The mathematics is known (center vortices, `N`-ality).

| condition | answer |
|---|---|
| moving it leaves no trace | holds for defects whose turn moves no place (`carry_unseen`, `around_eq_inside`) |
| taking one kind round the other gives `-1`, not put in | follows from the first, for turns on pairs of determinant `1` (`carried_round`); on triples it is a cube root of one (`unseen_root`) |
| it has a cost | **not from smooth turns alone**: a half turn spread over `n` squares costs at most `π²/(2n)` (`spread_cost`, `no_least_cost`). With finitely many turns there is a least cost (`least_cost`) |

* **Points and lines.** In three directions a defect is a line and cannot end (`no_end`). What can be a point is the end
  that is carried round it. On triples three lines can meet (`three_lines_meet`), on pairs not (`no_three_on_pairs`).
* **What stands alone.** On triples, only groups with ends minus opposite ends a multiple of 3 are unchanged by every
  unseen turn (`stands_alone`): three together, or one with its opposite, as with quarks.
* **Run (2026-12-31):** ends given a mass, a spin and a hop by hand make a pion, rho, proton and delta with published masses, and the proton keeps most of its mass as that of the ends goes to zero, with
  the Wilson term of `Doublers.lean` or without it ([tools/pair-force](../tools/pair-force/README.md)).
* **Three links that meet (2026-12-31):** hold each link as a pair, whose hidden turn moves no place. Going round three links that
  pull equally hard and balance gives `−(t₁ t₂ t₃)/8`, with `t` their lengths, so the sign is `−1` whatever the lengths, directions and hidden turns (`Star.lean`: `round_turn`, `round_star`,
  `sign_star`). The mathematics is known (Pancharatnam's phase). The joint is taken to multiply its links. One that adds pairs is not treated, and there the turns do move the place.
- **What keeps count of ends.** If only turns of determinant `1` are names, two ends at a joint are the same as one opposite end, and the count is kept only up to threes. If every turn of all ends at once is a name, ends less opposite
  ends never changes, and a joint without an opposite joint has the number `0`. The two statements say the same, so this is no reason for the count (`Counting.lean`: `two_as_opposite`, `thirds_keep`, `all_iff`, `joints_pair`).
* **Open:** what gives a defect its cost; and what an end is, since nothing here gives it a mass, a spin or a kind.

### The baseline: known physics on qubits

[docs/baseline.md](docs/baseline.md). Rung 0, the free Dirac walk in 1 + 1D, is done (`DiracWalk.lean`): a
translation and one scaled unitary per site give the light cone, exact probability with the scale deferred, and the
dispersion `cos ω = cos μ · cos k`; the one-particle mass coin is Clifford only at `μ ∈ {0, π/4, π/2}`, and
`tools/DiracWalkBench.java` measures that `π/4` is already far from the continuum Dirac equation, so every Dirac-like
mass is magic. Rung 1 is in progress (`FermionWalk.lean`): the coin on two qubits is `1 ⊕ C ⊕ det C`, a matchgate at
every mass, with the scale deferred per particle; on qubits it is magic at every mass but `μ = π/2` (`iSWAP`); two
fermions walk as Slater determinants of one; and `tools/FermionWalkBench.java` checks exactly that the qubit circuit's
`k`-particle sectors are the `k × k` minors of the one-particle walk. The walk in 3 + 1D (`WeylWalk.lean`) splits the
spinor along `σ_x`, `σ_y`, `σ_z` in turn, one axis at a time: scale 64, a light cone in every axis, the BCC lattice's
eight neighbours, and the dispersion `cos ω = c_x c_y c_z + s_x s_y s_z`; the Dirac walk pairs both handednesses with
the mass coin and gives `cos ω = (n/√s)·cos ω_W`. `tools/WeylWalkBench.java` measures it against the continuum: exact
along an axis, a parity-odd anisotropy of relative order `|k|` along the body diagonals. Many fermions in 3 + 1D (`FermionWeyl.lean`):
each axis factors into a basis change, a shift and the change back, and the basis changes along `x` and `y` are magic
on qubits; `tools/FermionWeylBench.java` checks the circuit exactly on up to 18 qubits and measures Jordan–Wigner's
cost, about `L⁵` adjacent swaps per tick for a local walk of `L³` sites. A first interaction (`ThirringWalk.lean`): the
Thirring meeting `exp(iχ n₀ n₁)` between the two half-shifts, a scaled unitary of scale `|z|²` that is a matchgate only
at `χ = 0` and Clifford only at `χ ∈ {0, π}`; the two-particle tick keeps antisymmetry and total momentum and scales
the total by `|z|²(n² + m²)²`. `tools/ThirringWalkBench.java` checks the qubit circuit exactly and finds exactly one
two-particle bound state at every total momentum tested, for both signs of `χ`, with the one-site molecule at `χ = ∓K`, as
Bisio et al. find; at small mass they converge at second order to the continuum two-body problem on the empty state,
one bound state of mass `2m·|sin(χ/2)|` with the crossing phase `χ` taken over unchanged. With the lower band filled
(`tools/FilledSeaBench.java`): Bisio et al.'s meeting couples the walk's two doubled flavours to each other; with the
meeting on the coin's own pair, each flavour is exactly a brickwork of one fSim gate, Aleiner's Bethe-solvable circuit
and the Destri–de Vega light-cone lattice of the massive Thirring model. Exact spectra on 10 and 14 qubits find
breathers only for `χ < 0`, at `1.8161 M` against sine-Gordon's `1.8168 M` at `χ = −0.5`, but 15–31% high at strong
coupling on those rings. Aleiner's Bethe equations (`tools/BetheBench.java`) reproduce those exact spectra to every
printed digit, and on rings up to 2146 qubits, extrapolated to `μ → 0`, put the first breather at sine-Gordon's mass
to 0.00%, 0.03%, 0.11% and 0.20% at `χ = −0.5, −1, −π/2, −2`, with `p = (π − |χ|)/(π + |χ|)` and no fitted constant.
The higher breathers are `n`-strings centred on the upper root line; their exact solutions are the exact spectra's
states on small rings, and on large rings the whole tower comes out at sine-Gordon's masses,
`√3·M` at `χ = −π/2` to 0.04% and all four breathers at `χ = −2` within 0.2%.

The ladder is paused there, and rung 1's step is entered in the reframe note's ledger of unforced bits
(`TessWalk.lean`). A 1 + 1D site is one tessarine, the two movers its halves. Motion is translation by the halves,
through the zero divisors `1 ± j`. No tessarine multiplication is the mass: the mass is the flip `j ↦ −j`, the only
automorphism that fixes the charge phase `i`. Every parity-symmetric coin is the mass coin up to a phase. So the
one-body step is forced up to the mass angle, and the many-body walk adds the exterior algebra and one on-site phase
`χ`. What the algebra leaves free is the two angles `μ` and `χ` and where the meeting sits. In the sketch's
conjugated variables the Dirac mass is antilinear: §3c's `charge_forbids_mixing` does not reach it, and on a
particle at rest it is §3c's clock.

### Open

* **Open:** leptons (charge −3) and the nonabelian and gravitational anomalies on
  the lattice, and the matter content. An Eisenstein embedding inside the tessarines themselves; `ℤ[ζ₁₂]` holds both beside them.
  "Exactly four square roots of `k`". Zeros that keep their order through a
  cancellation. Endpoints as shadows (the sign of the leading coefficient). Every engine prototype. The
  test plan is Section 11 of the hypothesis.

The Bell correlations work that began here became an experiment of its own,
[`BellCorrelations`](../BellCorrelations/README.md), and its working theory is now the rotor direction in
[`CliffordMachine`](../CliffordMachine/docs/rotors-and-bell.md).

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
| `Derivative.lean` | the `ε` coefficient as the derivative, for polynomials over `ℚ` with `ε` free: `taylor_ε`, `taylor_unique`, `coeff_one`, `coeff_factorial`; `Near z a b`, a value and its rate, with `Near.unique` and the sum, product and chain rules; `derivative_rule`; orbits, `orbit_near` on a line and `kick_orbit_near` in the plane, `tangent_det`, `kickJ_cat`; `value_ne_zero`, `mul_eq`, `held_wrong_rate`; under `ε² = 0`, `sq_root_no_ε`, `sq_root_near`, `tess_root` |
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
| `Lattice12.lean` | `ℤ[ζ₁₂]` as a commutative ring with conjugation (a `StarRing`), and an integral domain: `gnorm`, `gnorm_mul`, `gnorm_eq_zero`, by descent `sq_add_sq_ne_three`; spinors `ψ₀ + ψ₁·ω` (`ES`), `egamma_esmul`; `gauge_covariant12`, `dirac_gauge12`; `charge_covariant`, one link field for every charge; `plaquette_gauge12`, `plaquette_pow`; `landau12_plaquette`, `landau12_charges`, `landau12_not_gaussian`; `D12_gauss` |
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
| `Gap.lean` | any Hermitian operator: `eigen_gap`, `GapSignature`, `gapSignature_of_eigen`, `signature_stable` |
| `Bound12.lean` | absolute values in `ℤ[ζ₁₂]` bounded in whole numbers: `oct_spec`, `lin3_spec`, `bd_spec` |
| `Gap4D.lean` | the column certificate: `col`, `walk_eq`, `resid_eq`, `chkCol`, `gap_of_columns`, `gapSignature_of_gap`, `signature_of_index` |
| `Gap4DQ1.lean`, `Gap4DQ11.lean`, `Gap4DOpp.lean`, `Gap4DOne.lean` | the four gap certificates, generated data with one kernel-checked theorem per column, and their `gap` and `gapSignature` |
| `Gap4DIndex.lean` | `gap_4d`, `index_near` |
| `../tools/GapCert.java` | not in the library: finds the gap certificates in floating point and writes their files |
| `Colour4D.lean` | matrix links: `HcN`, `formN`, `gapSignature_sum`, `formN_diagonal`, `Small`, `hop_projector`, `fwN_small`, `formN_near`, `index_near_diagonal`; `IndexN`, `indexN_unique` |
| `NonAbelian4D.lean` | SU(2): `base_mem`, `index_two`, `twist_mem`, `twist_index`, `twist_not_commute`, `twist_not_abelian` |
| `../tools/IndexRows.lean` | not in the library: writes the gap rows of the four 4D certificates; their vectors come from `certgen/Tri4.java` in [lattice-exact](https://github.com/sibarum/lattice-exact), which regenerates all four byte for byte |
| `Conservation.lean` | `ev`, `ev_sum`, `ev_injective`; `frame_sum`, `balance_every_frame`, `conserved_every_frame`, `invariant_mass`; the decay `decay_rest`, `decay_boosted`, `decay_masses`; on the torus of `Index4D.lean`, `trans`, `up_up`, `dn_up_comm`, `Hop_trans`, `Hop_trans_const`, `Hop_smul`, `momentum_kept`, `eigen_trans`, `wave_trans`, `wave_kept`; `dinner_slash`, `continuity` |
| `Particles.lean` | the particle sketch's algebra. 1+1 tessarines: `tnorm`, `mul_conjJ`, `real_norm`, `coupling_parts`, `cayley_balanced_iff`, `turn_keeps_norm`, `cayley_boost`. 3+1 labels: `momentum` (`ψψ† + χχ†`), `mass_eq_coupling`, `massless_iff`, `two_photons_mass`, `rayDot`, `two_photon_mass`, `null_dot_bound`, `lightRay_time_nonneg`, `two_photon_mass_range`, `back_to_back`, `momentum_transform`, `phase_invisible`, `cross`, `photons_interfere`, `interference_sees_phase`. Over any commutative star ring: `nullR`, `momentumR`, `couplingR`, `nullR_det`, `mass_eq_couplingR`, `massless_iffR`, `nullR_mulVec`, `momentumR_transform`, `phase_invisibleR`, `null_eq_nullR`. Over `ℤ[ζ₁₂]`: `zeta_unit`, `phase_invisible12`, `zeta_not_gaussian`, `mass_eq_coupling12`, `momentum_transform12`, `massless_iff12`, `null_gauss`. The field step: `traceless_sq`, `cayley_pair`, `det_one_add`, `field_keeps_mass`. The field of a source: `tl2`, `drift_invariant`, `det_tl2`, `tl2_conj`, `source_covariant`, `coulomb`, `cone_quadratic`, `cone_discriminant`, `null_root_free`. Signs: `fieldOf`, `lorentz_force`, `moving_source`, `electric_push`, `magnetic_turn`, `parallel_currents`. The meeting: `det_add_two`, `adjugate_add_two`, `mirror`, `mirror_sum`, `mirror_det`, `mirror_null`, `mirror_rest`, `mirror_twice`, `absorb_raises_mass`, `compton_backscatter`. Patterns: `collinear_no_magnetic`, `neutral_no_net_push`, `composite_heavier`, `bare_mass_nonneg`, `field_within_mass`, `field_from_coupling`, `null_source_no_field`, `null_scale`, `mirror_raises_height`, `cross_det`, `cross_opposite`, `no_free_emission`, `kick_transverse`, `kicks_telescope`, `field_square`, `null_mink`, `one_ratio`. Charge: `charge_from_type` (`6Q = 3(B − L) + 3s` on both halves), `tOf`, `t_ternary`, `t_is_bit`, `yukawaCheck`, `mass_keeps_charge`. The internal clock: `halves`, `mix`, `mix_keeps_label`, `label_fixes_halves`, `mix_coupling`, `lorentz_commutes`, `tick_unitary`, `tick_det`, `axial_phase`, `one_half_moves`. Chirality: `conjSpinor`, `right_half`, `right_law`, `null_conjSpinor`, `dirac_right`, `dirac_left`, `vector_phase`, `charge_forbids_mixing`. Spin: `spin`, `mink`, `mink_self`, `spin_orthogonal`, `spin_length`, `spin_transform`, `mink_transform`, `tick_unitary'`, `det_real`, `mink_time`, `spatialDot`, `field_keeps_spin_angle`. The clock: `clockW`, `clock_spin`, `clock_turn`, `clock_eigen`, `clock_opposite`. Magic: `pauliX`, `pauliY`, `pauliZ`, `hadamard`, `hadamard_clifford`, `tick5_conj_X`, `tick5_not_clifford`, `eigen_pow`, `toZMod5`, `tick5_never_closes`, `norm_le_one`, `unit_scale_entries` |
| `Reading.lean` | the hidden quotient: `instCommRing`, `split`, `split_injective`, `split_mul`, `readPlus`, `readMinus`, `readPlus_eq_zero_iff`, `hidden_half`, `one_sub_j_hidden`, `zero_divisors`, `field_hides_nothing`, `reading_kills_commutators`, `anticommuting_unreadable` |
| `Occupancy.lean` | probe 6, occupancy against hydrogen: `Fermion`, `Val`, `base`, `val`, `conj`, `q6`, `charges`, `Outcome`, `meet` (rule A, refuted), `tPair`, `positronium_tPair`, `electron_up_annihilate`, `electron_up_charge`, `electron_neutrino_annihilate`, `zero_iff_conj`, `positronium`, `electron_down`, `capture_type`, `exclusion`, `proton`, `proton_builds`, `hydrogen_neutral`, `hydrogen_annihilates`; one fermion per site: `meetOne`, `annihilate_iff_conj`, `never_combine`, `positronium_one`, `protonQuarks`, `hydrogen_stable`, `channels`, `pionMinus`, `pion_capture`, `leftover`, `pion_other_color` |
| `DiracWalk.lean` | baseline rung 0, the 1 + 1D Dirac walk: `coin`, `step`, `step_local`, `light_cone`, `massless`, `transfer`, `plane_wave`, `transfer_char`, `dispersion`, `staggered`, `massCoin`, `massCoin_unitary`, `normSq`, `coin_norm`, `total`, `total_step`, `massCoin_conj_X`, `massCoin_conj_Z`, `massCoin_clifford` |
| `FermionWalk.lean` | baseline rung 1, many fermions in 1 + 1D: `Two`, `fockTable`, `fock`, `fock_one`, `fock_mul`, `fock_conserves`, `fock_matchgate`, `fock_massCoin_scale`, `fswap`, `fswap_eq`, `iswap`, `iswap_eq`, `pauli`, `pstr`, `pauli_pattern`, `fock_conj_entries`, `fock_not_clifford`, `sh`, `step_apply`, `step2`, `step2_apply`, `step2_antisymm`, `wedge`, `step2_wedge`, `total2`, `total_eq`, `total2_swap`, `total2_step2` |
| `WeylWalk.lean` | baseline rung 1, the walk in 3 + 1D: `Site`, `e`, `sig`, `ax`, `axR`, `weyl`, `weylR`, `box`, `box_step`, `box_ax`, `box_weyl`, `light_cone`, `tr1`, `tr1R`, `ax_plane_wave`, `axR_plane_wave`, `weylT`, `weylRT`, `weyl_plane_wave`, `weylR_plane_wave`, `cayley2`, `eigen2`, `tr1_det`, `tr1R_det`, `weyl_det`, `weyl_trace`, `weyl_dispersion`, `tr1_mul_tr1R`, `weyl_mul_weylR`, `dirac_dispersion`, `gi`, `norm_split`, `norm_proj`, `total3`, `total_ax`, `total_axR`, `total_weyl`, `total_weylR`, `dirac`, `totalD`, `total_dirac`, `dirac_plane_wave` |
| `FermionWeyl.lean` | baseline rung 1, many fermions in 3 + 1D: `vX`, `vY`, `vX_unitary`, `vY_unitary`, `ax_factor_x`, `ax_factor_y`, `ax_factor_z`, `fock_conj_ZI`, `fock_magic`, `vX_magic`, `vY_magic` |
| `ThirringWalk.lean` | baseline rung 1, a first interaction: `thirring`, `thirring_apply`, `thirring_scale`, `thirring_comm_fock`, `thirring_matchgate`, `thirring_matchgate_iff`, `pauli_pattern_X`, `thirring_conj_entries`, `thirring_not_clifford`, `Field2`, `mv`, `coin2`, `meet`, `sh0`, `sh1`, `tick2`, `mv_mv`, `sh1_add_sh0`, `step2_eq`, `tick2_free`, `tick2_antisymm`, `tick2_translate`, `sum_shift`, `total2_mv`, `total2_meet`, `total2_coin2`, `total2_tick2` |
| `TessWalk.lean` | rung 0 in the tessarines, the algebra tested against the baseline: `rp`, `rm`, `ext_halves`, `U`, `rp_U`, `rm_U`, `rp_j`, `rm_j`, `jflip`, `jflipHom`, `plus_jflip`, `minus_jflip`, `jflip_i`, `im`, `coinT`, `coinT_halves`, `pair`, `coinT_massCoin`, `no_mult_mass`, `coinT_charge`, `tstep`, `step_eq`, `sq_eq_one`, `U_eq`, `decomp`, `aut_fix_i`, `coin_forced`, `sketchCoin`, `sketchCoin_dirac`, `sketch_not_linear`, `sketch_charge`, `sketch_rest`, `massCoin_mat`, `mat_diagonal` |
| `Z12Walk.lean` | question 0, a Weyl walk with its sites in ℤ[ζ₁₂]: `proj`, `proj_sq`, `proj_orth`, `proj_orth'`, `proj_add`, `proj_herm`, `Field`, `hop`, `unhop`, `hop_inv`, `zeta_hops_unit`, `firstOrder`, `firstOrder_views` |
| `TwistWalk.lean` | question 0 with a third axis, the Galois-twisted hop on ℤ[ζ₁₂]: `sig5`, `sig5_add`, `sig5_mul`, `sig5_sig5`, `sig5Hom`, `sig5_i`, `sig5_omega`, `rt3`, `rt3_sq`, `sig5_sqrt3`, `sig5_rt3`, `zeta_sub_zeta5`, `act`, `tmul`, `act_tmul`, `tw_sq`, `clifford_triple`, `axes_four`, `axes_twelve`, `star_anticomm` |
| `Conformal.lean` | tessarines and a null pair as Cl(4,1), in any ring satisfying its relations (`CGA`): `E_sq`, `I3_sq`, `I5_sq`, `I3_mul_E`, `I5_comm_*`, `ofTess`, `ofTess_mul`; `n_sq`, `nb_sq`, `nb_mul_n`, `n_mul_nb`, `n_nb_anticomm`, `n_nb_comm`, `E_mul_n`, `n_mul_E`, `E_mul_nb`, `nb_mul_E`, `I3_anticomm_*`; `E_comm_e*`, `b*_comm_*`, `f_comm_ep`, `f_comm_em`, `f_sq`, `f_anticomm`, `f123`; `point`, `point_null`, `point_inner`, `transl_rev`, `transl_point`, `dil_rev`, `dil_point`; `gamma_sq`, `gamma_anticomm`, `gamma_anticomm_E`, `gamma0123`, `gamma5`, `n_eq_gamma`, `nb_eq_gamma`; `model`, `model_nontrivial` |
| `ConformalOrder.lean` | the integer forms of tessarines + null pair (plan step M0.1): `Cq`, `Cq.mul`, `toCGA`, `toCGA_one`, `toCGA_add`, `toCGA_mul`; `mat`, `mat_one`, `mat_add`, `mat_mul`, `mat_injective`, `O`, `range_mat`; `ofNull`, `toCGA_ofNull`, `mat_ofNull`, `inR`, `range_ofNull`, `inR_mul`, `R`, `mat_inR_iff`, `range_mat_R`; `R_subset_O`, `two_mul_mem_R` |
| `ConformalCatalogue.lean` | the operations on tessarines + null pair (plan step M0.2): `grade`, `rev`, `cliff`, `adj`, `det`, `tess`; `grade_mul`, `rev_mul`, `cliff_mul`, `adj_mul`; `tess_mul`, `grade_tess`, `rev_tess`, `cliff_tess`, `adj_tess`; `grade_ofNull`, `rev_ofNull`, `cliff_ofNull`, `adj_ofNull`; `mul_adj`, `adj_mul_self`, `det_mul`, `det_ofNull`, `det_mat`, `mat_adj`; `trace_mat`, `inv_mat`, `null_classes`; `idempotent_iff`, `idempotent_M`, `idempotent_M_not_O`; `toCGA_grade`, `toCGA_rev`, `toCGA_cliff` |
| `Defects.lean` | when a defect counts as a particle: `Unseen`, `unseen_scalar`, `unseen_root`, `unseen_pair`, `carried_round`; `carry`, `carry_unseen`; `square`, `around`, `around_eq_inside`; `faceXY`, `faceYZ`, `faceZX`, `cube_closed`, `no_end`, `three_lines_meet`, `no_three_on_pairs`; `stands_alone`; `cost`, `spread_cost`, `no_least_cost`, `least_cost` |
| `Star.lean` | three links that balance: `length`, `height`, `across`, `turn`, `meet`, `round`, `Balanced`; `round_turn`, `core`, `round_star`, `sign_star`; `round_loop` and `balanced_loop` for the pairs `(1, 1)`, `(1, x)`, `(1, y)` with `x + y = −1`, `x y = 1` |
| `Counting.lean` | what keeps count of ends: `joint`, `joint_turn`, `two_as_opposite`, `told_apart`; `Same`, `part_keeps`, `thirds_keep`, `thirds_lose`, `sixths_keep`, `all_iff`, `all_keep`, `joints_pair`, `joint_alone` |
| `Copies.lean` | ways to have a family more than once: `mirrored` (one more pair gives mirrored partners), `thirds` and `half` (Koide's relation between three masses) |
| `KeptApart.lean` | why a quark does not turn into an electron, if matter stays apart from antimatter: `matter_kept`, `quarks_kept`, `weak_side`, `split`; and `alone_keeps_matter`, from an electron that stays itself |
| `FivePairs.lean` | one family of particles from five pairs of ports: `charge_is_turn`, `weak_one_half`, `charges`, and `joint` (three ports multiply to the determinant) |
| `OnePair.lean` | a quark's two halves and its mass from one pair of ports whose order matters: `halves`, `carry`, `einstein`, `left_turn`, `mix` |
| `Alignment.lean` | values named by how they differ, and alignment inside the constraints ([note](docs/alignment.md)): `one`, `zero_one`, `plus_minus`, `kept`, `opposite`, `passes` |
| `HeldPair.lean` | what holds the mass pair: `empty_fits` and `empty_is_lowest` (all zeros satisfy every graph without a typed number), `held_or_empty`, `held_turns` |
| `OpenMass.lean` | the mass as two open ports: `one_port` (one port allows only half a turn of the left half), `two_ports`, `same_gap` (up less down is neutrino less electron), `thirds`, `neutron` |
| `OneLoop.lean` | a third of a turn and a quark's two halves: `third` (three nodes force a third, with no number typed in), `halves`, `third_iff`, `not_both`, `turn_passes`, `any_factor` |
| `docs/baseline.md` | the baseline: known physics on qubits as a ladder of quantum cellular automata, the method per rung (Lean, exact run, comparison at the same size, cost ledger), rung 0's results, rung 1's so far and its next steps |
| `docs/charges.md` | where `3(B − L)` comes from, step by step: `Z12`, anomaly cancellation, mass, the chain and its inputs |
| `docs/particles.md` | the particle sketch: rules, energy-momentum as two spinor halves with mass their coupling, the field step and the field of a source, the type as a point of the anomaly lattice, spin and size, open questions |
| `docs/units-and-readings.md` | the reframe of 2026-12-18: the step built from translations, ring units and scaled unitaries only; the sketch's readings and what descends to them; its rules for motion and meetings set aside as targets; questions 0–4 and the ledger of unforced bits |
| `docs/particle-probes.md` | the working list of what to probe next in the particle sketch, each entry marked proof, model or numeric |
| `docs/tessarines.md` | the tessarine work explained stage by stage: the split, rotations and boosts, two axes, light rays and events, orders and shadows, Weyl spinors, the Clifford relation, its covariance, the Dirac current, the lattice gauge coupling with `Z4` and `Z12` phases, the axial charge, the doublers and Ginsparg–Wilson, with each stage's theorems |
| `docs/conformal.md` | tessarines plus Cl(4,1)'s null pair: where `i`, `j`, `k` sit, `j` as the null pair's commutator, the 2 × 2 structure, points with the quotient deferred, the Dirac reading, unforced bits and open hypotheses |
| `docs/hypothesis.md` | the hypothesis document: purpose, representation, motion classes, unit algebra, engine design, the electromagnetism problem and the test plan |
| `docs/physics-map.html` | the physics map, a self-contained page: the commitments, the three lanes (space, charge, particles) with each piece's status, the physics it matches and its theorems, a particle as two light rays to boost and turn, the charge wheel, Clifford against magic, the mirror as Compton backscatter, one fermion per site, and what is open or at risk. Exported from a claude.ai artifact; update it when a lane changes |

## Building

```
lake build AlgebraicPhysics
```

`lake build` builds it too, as a default target. `lake env lean AxiomCheck.lean` checks its axioms.
