# Algebraic physics engine: hypothesis document

Dec 12, 2026 · @James

Working draft: <https://claude.ai/artifact/KH3QJ9eM43WJq67YdGMcUA>. This file is the repository's copy, merged from the draft (last on 2026-12-13) with the Lean statuses kept here.

## Purpose and status

This document is the working hypothesis for an algebraic physics engine: one algebra of unquotiented pairs whose units cover every kind of 2D motion, with a nilpotent layer that carries derivatives. It is a starting point for formal work in Lean, not a claim of results.

The central open problem is electromagnetism. The local field already has a home in the algebra (Section 8). The spinor-sign question (H1′) is settled in Lean as a consistency check, and the space side now reaches Weyl spinors, the Clifford relation and a Lorentz-covariant Dirac equation (Section 4). The Dirac equation is coupled to lattice gauge fields with Z4 and Z12 phases, vector and axial, with its doublers and the Ginsparg–Wilson relation (Section 8). Where 3(B − L) comes from now has an answer in Lean from stated inputs: the matter content, anomaly cancellation, and that the charge is conserved for massive fermions. What remains open is anomaly cancellation on the lattice itself, the matter content, and the continuum limit.

Status labels used throughout:

- **Established**: standard mathematics or physics, with a named source.
- **Derived here**: worked out in the founding conversation and checked by hand or by computation, not yet in Lean.
- **Hypothesis**: a conjecture to test. Each one has a test in Section 11.
- **Proved (Lean)**: checked in cott-lean, with the file named. Everything so far is in the `AlgebraicPhysics` library.

Framing: this is a low-level simulation of physics using mathematics. It makes no ontological claim. Where a match to physics looks striking, it stays a hypothesis until a theorem forces it without the target being put in by hand.

## Representation: unquotiented pairs

Every value is a pair (p, q), kept unquotiented. Its reading as a number is p/q, and its reading as a vector is q + ip. Dividing out the common scale (the quotient) gives a point of the projective line. The engine works on the pairs and only reads off quotients when needed.

### The tangent convention: p/q = tan, not tan(θ/2)

A pair stands for the slope of its vector: p/q = tan(arg(q + ip)). This differs from the standard Cayley (half-angle) parametrization, where a rotation by θ is coded as t = tan(θ/2).

- **Quotient level:** a slope fixes a line, not a direction, so a projective point determines θ only modulo π.
- **Pair level:** the signs of p and q restore θ modulo 2π, and the size of the pair keeps the magnitude.
- **Consequence:** the quotient loses exactly one bit (θ versus θ + π) plus the scale. The engine keeps both.
- **Spinor reading (both coexist):** the same pair supports both readings. What differs is the transformation law: a physical rotation by θ multiplies a vector-type pair by e^(iθ) and a spinor-type pair by e^(iθ/2), so for a spinor p/q = tan(θ\_physical / 2). Each quantity carries its own law, fermion-type quantities the spinor law and boson-type the vector law. The laws are linked by squaring: (q + ip)² = (q² − p²) + i·2pq, so a spinor pair (p, q) gives the vector pair (2pq, q² − p²), which is Euclid's parametrization of Pythagorean triples.

### Signed endpoints

The sign sits in whichever entry is nonzero.

| Endpoint | Pair | Sign carried by |
| --- | --- | --- |
| +0 | (0, 1) | denominator |
| −0 | (0, −1) | denominator |
| +∞ | (1, 0) | numerator |
| −∞ | (−1, 0) | numerator |

Two maps relate them:

- **Partner map** x ↦ −1/x, on pairs (p, q) ↦ (−q, p). On the vector q + ip it is multiplication by −i, a quarter-turn. It cycles +∞ → +0 → −∞ → −0 → +∞, so it has order 4 on pairs but order 2 on projective points. The difference is the sign bit.
- **Reciprocal** x ↦ 1/x, on pairs (p, q) ↦ (q, p). It swaps 0 and ∞ and keeps each sign.

On the projective circle, 0 and ∞ are the two points where the positive and negative arcs meet, and the partner map exchanges them. Sign language for 0 and ∞ is an analogy at the point level; literally, the sign lives in the representatives.

### One pair, three readings

The same pair means different things depending on how it is read:

| Pair | Projective value p/q | Vector q + ip | Ring element q + p·(generator) |
| --- | --- | --- | --- |
| (0, 1) | 0 | 1 | 1 |
| (1, 0) | ∞ (the endpoint) | i | the generator g: i under ⊗, ζ₃ under eis |

So infinity and a ring's generator are one pair, and 0 and 1 are one pair: ∞ is to g as 0 is to 1.

Multiplying by the generator is an elliptic Möbius map, with the rotation set by the product:

- **Gaussian (⊗):** (p, q) ↦ (q, −p), so x ↦ −1/x. Order 4 on pairs, order 2 on points, fixed points ±i.
- **Eisenstein (eis):** (p, q) ↦ (q − p, −p), so x ↦ (x − 1)/x. This is a 120° rotation (t = 1) fixing e^(±iπ/3), of order 3 on points. The unit 1 + ζ₃ has order 6 on pairs and 3 on points.

The projective quotient kills exactly ±1, the only scalar units: Z4 drops to Z2 and Z6 drops to Z3. The −1 it kills is the sign bit of the tangent convention, which is also the spinor sign (Section 8).

### ω as a free variable

ω = 1/ε is a free variable, not an ordinal and not the projective point at infinity. That point, the endpoint ∞ = (1, 0), is its shadow. Arithmetic is then rational-function arithmetic in ω, which is a field.

| Expression | ω collapsed to the endpoint ∞ = (1, 0) | ω as a free variable |
| --- | --- | --- |
| ω + ω | (0, 0) | 2ω |
| ω − ω | 0 | 0 |
| 0 · ω | (0, 0) | 1 (a multiplicative zero acts as ε) |
| ω / ω | (0, 0) | 1 |
| ω + 1 | ω | ω + 1 |

With ω free, associativity holds: (ω + ω) + 1 = 2ω + 1 = ω + (ω + 1). Unlike ordinals, 1 + ω = ω + 1. The projective point at infinity is recovered as the limit ω → ∞, which forgets rate and direction, the same information the pair keeps.

### Zero, infinity and the indeterminate

One free variable, ε, and its inverse record what each degenerate value would lose:

| Degenerate value | Free variable | What it records |
| --- | --- | --- |
| 0 | ε | rate of vanishing |
| ∞ | ω = 1/ε | rate of growth |
| 0/0 | none needed | a ratio of zeros, carried by their coefficients: (a·0)/(b·0) = a/b |

Values are ranked by **order**, the power of ε: … ω² ≫ ω ≫ 1 ≫ ε ≫ ε² ≫ …. Orders add under multiplication, and in a sum the lowest order wins, so ε² + ε³ has order 2. 1/0 and 0/1 are at the same order with opposite signs (−1 and +1), because ε·ω = 1. **Proved (Lean, `Zero.lean`).**

Rules:

- **Additive zero is exact.** Inserting +(x − x) anywhere changes nothing and leaves no residual.
- **Multiplicative zero acts as ε.** a·0 = εa, a/0 = aω, so (a·0)/0 = a, 0·ω = 1 and εⁿ·ωⁿ = 1. Each zero factor adds one order (0·0 = ε²). Values aεᵏ form a group under multiplication.
- **First-order pairs keep the rate.** (0, q) is ε/q and (p, 0) is p/ε, so (0, 3)·(5, 0) = 5/3 and (0, 1)·(1, 0) = 1. Chains of products need explicit powers of ε in the entries, because literal zeros cannot record the order.
- **Zeros keep direction.** A zero coefficient on a unit keeps the unit: 0i·2j = 2εk.
- **0/0 needs no variable of its own.** Every multiplied zero is the same ε, so zeros reached by different routes differ only in their coefficients, and their ratio is the ratio of those: (a·0)/(b·0) = a/b, and 0/0 = 1. The direction of approach that a blow-up of the origin would record is already in the coefficients. An earlier draft had a free ⊥ = ε₁/ε₂ for two independent zeros; nothing in the algebra produces a second, independent ε, so it is dropped.

**Zero as explicit types.** The rules above give zero more than one role, so each role gets its own type rather than a contextual reading:

| Type | Comes from | Behavior |
| --- | --- | --- |
| Exact zero | x − x, any exact cancellation | additive identity; never a denominator |
| Residual aεᵏ (a ≠ 0) | multiplying by zero, or ε itself | invertible; carries order k |
| Endpoint ±0 | the pair-level shadow of ±ε | keeps sign, drops rate |

- Multiplying by an exact zero is an explicit conversion (exact zero → ε) written in the term, so a·(b − b) and ab − ab are visibly different terms.
- Distributivity is a typed lemma: a·(b + c) = ab + ac whenever none of b, c and b + c is an exact zero. **Proved (Lean, `Zero.lean`).** The weaker condition first stated here, b + c not an exact zero, is not enough: with an exact-zero summand, a·(0 + c) = ac but a·0 + a·c = ac + εa.
- The guards become types: denominators are residuals or nonzero values, so (0, 0) is unrepresentable.
- Open design choice: whether a cancellation between residuals (εa − εa) returns a plain exact zero, forgetting the order, or a zero tagged with order k that converts to ε^(k+1) when multiplied. `Zero.lean` takes the first and proves the order is forgotten; the second is not yet modelled.

No normalization rule is needed: (0, 0) cannot be constructed, given two guards. Division is total (x/0 = xω gives (x, ε), not an exact (x, 0)), and exact endpoint seeds either take ε form (ω = (1, ε)) or live in their own type outside field multiplication.

The quotients form a chain: free variables (every order) → pairs (first order; rate and sign) → projective points (neither). The signed endpoints are shadows: ε → +0, −ε → −0, ω → +∞, −ω → −∞. Indeterminate forms are exactly where the projective quotient fails to respect multiplication.

Costs:

- **Distributivity fails at exact cancellations.** a·(b − b) = εa, but ab − ab = 0. The engine evaluates processes in the order they occur (Section 7, working principles), so this is accepted; distributivity holds as a conditional lemma wherever no sum cancels exactly.
- **1/(1/0) = ε,** whose shadow is 0: the round trip returns an infinitesimal.
- **Open:** a cancellation between residuals (εa − εa) gives exact 0, which a later product turns into ε rather than ε², so the order the residuals had is lost.

### Values as closures of operations

A value is the closure of the operations that produce it, not a digit string. The real numbers are themselves a quotient: Cauchy sequences (converging processes) identified when they share a limit. A digit string is one representative of such a class. The engine keeps the process.

**Attractors.** Which values have finite closures depends on which operations are primitive:

| Kind | Process | Finite closure | Examples |
| --- | --- | --- | --- |
| Algebraic attractor | one fixed rule repeated (autonomous) | yes: the fixed-point equation | φ, fixed point of r ↦ 1 + 1/r |
| Transcendental attractor | rule depends on the step count (non-autonomous, a pullback attractor) | not with field operations alone | e = Σ 1/k!; π/4 = 1 − 1/3 + 1/5 − … |

- Any fixed point of a rational map with rational coefficients is algebraic, so a transcendental value cannot be an autonomous attractor of such a map. Its process must carry a counter, a clock.
- Continued fractions show the same split: eventually periodic ones are exactly the quadratic irrationals (Lagrange), φ = \[1; 1, 1, …\]; e = \[2; 1, 2, 1, 1, 4, 1, 1, 6, …\] has a counter-driven pattern; π's simple continued fraction has no known pattern, though Brouncker's generalized one is counter-driven.
- Primitives move the cost without removing it. With exp, e = exp(1) is finite. With sin, π is the superattracting fixed point of x ↦ x + sin(x) (derivative 1 + cos π = 0), but building sin from rational steps needs a counter again (k!).

**Tangent, sine, angle.** Each step down this hierarchy is a quotient that brings in a new class of numbers:

| Level | A rotation is represented by | Numbers needed |
| --- | --- | --- |
| Pair (tangent) | slope p/q | rational |
| Unit vector (sin, cos) | dividing the pair by its length √(p² + q²) | algebraic (square roots), rational only for Pythagorean pairs |
| Angle | arc length | transcendental (π) |

- Rotations with rational tangent compose exactly: x ↦ (x + t)/(1 − t·x). Half-turns (a sign flip) and quarter-turns (the partner map) are exact. π appears only when a rotation is measured as arc length.
- Angles carry branch cuts (defined only up to 2π), compose only through infinite series across different axes, and suffer gimbal lock; tangents have a pole at 90°, which pairs absorb as the endpoint ∞ = (1, 0). In the engine, angles are a readout, not state.
- Turn-fraction form: write a rotation as (−1)^a. Rotations about one center compose by adding exponents, exactly, with exponents in ℚ(φ). Coordinates are needed only to compose rotations about different centers, and that is where transcendental values return: by Gelfond–Schneider, (−1)^(2/φ²) is transcendental, so the golden step has no exact rational-tangent form. Its finite approximants are the Fibonacci rotations by F(n−1)/F(n) of a turn.

**Polar form as division with remainder.** n = q·d + r splits an integer into a count of whole cycles and a position within one. Polar form does the same: total angle = 2π·(winding number) + principal angle. Pairs keep one bit of the winding count, the parity of the half-turn count, which is the spinor sign. Clocks read only the remainder (phase within a cycle); elapsed time is the quotient, which has to be accumulated.

### The mediant

The mediant (a, b) ⊕ (c, d) = (a + c, b + d) is vector addition, so it depends on the representatives chosen. It is well defined on unimodular neighbors (|ad − bc| = 1), which is what makes the Stern–Brocot tree reach every rational exactly once. It is the main reason pairs must stay unquotiented.

## The four motion classes

Every invertible 2×2 matrix that is not a scalar multiple of the identity, read as a Möbius map, falls into exactly one of four classes, decided by one scale-free invariant:

t = trace² / det

Scaling the matrix by c multiplies trace² and det both by c², so t is well defined on the projective quotient. This is established (the standard conjugacy invariant of Möbius maps). What is specific here is reading all four classes, including the loxodromic one, off real matrices by allowing det < 0.

**Proved (Lean, `MotionClass.lean`).** The invariant is kept as an unquotiented pair (trace², det) of Gaussian integers, so real and complex matrices are covered together. Scaling a matrix by c scales the pair by c². The class is read from w = trace²·conj(det) and n = |det|²: loxodromic if w is not real or w < 0, elliptic if 0 ≤ w < 4n, parabolic if w = 4n, hyperbolic if w > 4n. It is unchanged by scaling the pair by any nonzero Gaussian integer, so it is a function of the point t. The degenerate cases stay apart: det = 0 with trace ≠ 0 is the null cone (t = ∞), and trace = det = 0 is the hole (0/0). On real matrices the class is exactly the range of t in the table below, and the founding examples (Fibonacci, cat map, shear, partner map, mediant quarter-turn, nilpotent shear, a projector) land in the classes given.

| Class | t | Motion | Example from the founding work |
| --- | --- | --- | --- |
| Elliptic | 0 ≤ t < 4 | rotation | mediant quarter-turn, t = 2; partner map x ↦ −1/x, t = 0 |
| Parabolic | t = 4 | shear | standard map's linear part \[1 1; 0 1\] |
| Hyperbolic | t > 4 | stretch | cat map \[2 1; 1 1\], t = 9 |
| Loxodromic | t < 0, or t not real | stretch and turn (spiral) | Fibonacci matrix \[1 1; 1 0\], t = −1 |

Useful formulas:

- Rotation by angle θ: t = 4·cos²(θ/2). So a quarter-turn gives 2 and a half-turn gives 0.
- Loxodromic map with multiplier k: t = k + 2 + 1/k. For Fibonacci, k = φ/ψ = −φ², so t = 2 − (φ² + 1/φ²) = 2 − 3 = −1.
- With real entries, t is real, so the only real route into the loxodromic class is det < 0 with trace ≠ 0. Requiring det = 1 removes it, which is why the usual real classification shows only three classes.

### Split-quaternion view

Real 2×2 matrices are the split-quaternions, with norm N = det. Write q = a + v, with scalar part a = trace/2 and vector part v, where v² is an ordinary real number. Then N = a² − v² and t = 4a² / (a² − v²).

| Vector part | Norm | t | Class |
| --- | --- | --- | --- |
| v² < 0 (i-like) | N > a² | 0 to 4 | elliptic |
| v² = 0 (null) | N = a² | 4 | parabolic |
| 0 < v² < a² (small j-like) | 0 < N < a² | above 4 | hyperbolic |
| v² > a² (large j-like) | N < 0 | negative | loxodromic |

The three vector types give the first three classes. The fourth comes from the norm going negative (the "divergent" split-quaternions: their powers alternate sign while one eigenvalue grows and the other shrinks).

### The cycle and its boundaries

Because t passes through ∞, the classes form a cycle:

loxodromic → half-turns (t = 0) → elliptic → parabolic (t = 4) → hyperbolic → zero divisors (t = ∞) → loxodromic

- **t = 0:** pure vectors (a = 0) of either norm sign, the half-turn involutions: rotation by π (N > 0) and x ↦ −x (N < 0). Only the second sits next to the loxodromic class.
- **t = ∞:** the null cone N = 0 (v² = a²), singular matrices. This is the wall between hyperbolic and loxodromic.

### Boundary cases

The invariant t does not settle every case on its own:

- **t = 4 includes the identity.** Scalar matrices also satisfy trace² = 4·det, so t cannot tell a shear from doing nothing. The classification covers non-scalar maps only; separating them at t = 4 needs the Jordan form (a shear is not diagonalizable).
- **Nilpotents have no t.** Rank-one maps give t = ∞, but nilpotent ones give 0/0. The cycle through t = ∞ therefore has a hole exactly where the shear generator N sits, and these elements are handled only in unquotiented coordinates.
- **Convention.** Standard references on complex Möbius maps treat hyperbolic as a special case of loxodromic (multiplier real and positive). This document uses four mutually exclusive classes: loxodromic means a stretch with a nontrivial turn.
- **t = 0 is a true boundary.** A rotation by π (det > 0) and x ↦ −x (det < 0) both have t = 0 and are half-turns on the Riemann sphere, but the second reverses orientation on the real line, and its slightly stretched neighbors are loxodromic.

### The null cone needs unquotiented coordinates

On the null cone the quotient fails, in two different ways:

- **Rank one with trace ≠ 0 (projection-like):** t = ∞. The homogeneous pair \[trace² : det\] = \[1 : 0\] handles it.
- **Nilpotent (trace 0, det 0):** \[0 : 0\], not a point. Only the full element carries its information.

As Möbius maps, null elements collapse the whole sphere to a point. Acting linearly on pairs they are ordinary: each kills one direction (its kernel) and maps onto one line (its image). When image and kernel coincide, q² = 0. This is the justification for keeping every level of the algebra unquotiented (Section 4).

## The unit algebra

The engine's motions come from exponentiating units. Within one complex plane, one complex number z decides the class of a unit m through m² = z. This is the class **on pairs**, the shape of the path e^(θm) traces in that plane. It is not the same as the class **on points** of Section 3, which reads only a ratio and ignores scale (see "Class on pairs versus class on points" below).

| m² = z | Exponential | Class |
| --- | --- | --- |
| z negative real (i² = −1) | e^(θi) = cos θ + i·sin θ | elliptic (rotation) |
| z = 0 (N² = 0, the shear generator N = \[0 1; 0 0\]) | e^(θN) = 1 + θN | parabolic (shear) |
| z positive real (j² = +1) | e^(θj) = cosh θ + j·sinh θ | hyperbolic (boost) |
| z not real | a boost with complex rapidity | loxodromic (spiral) |

The size of z only rescales θ. Its angle sets the pitch of the spiral: the rapidity per unit θ is √z, so the spiral's pitch is half the angle of z.

- m² = i or m² = −i: 45° spirals of opposite handedness. Complex conjugation swaps them.
- m² = 1 + i = √2·e^(iπ/4): a 22.5° spiral, mostly stretch.
- Fibonacci: multiplier −φ², rapidity ln φ + iπ/2 or ln φ − iπ/2. These are the same map, because a half-turn has no handedness. The Fibonacci step sits where the two spiral families meet.

### The founding construction

Units ε, i, j, k, m with

- ε a free infinitesimal (Section 2), with i² = −1 and j² = +1
- k = ij, with i and j commuting, so k² = i²j² = −1
- m² = k

Commuting i and j make this the tessarines (a form of the bicomplex numbers). If i and j anticommuted instead, this would be the split-quaternions and k² would be +1. Commutativity is a design choice and should be stated explicitly in Lean.

**Splitting into two complex planes.** With e₊ = (1 + j)/2 and e₋ = (1 − j)/2, the algebra splits into two independent copies of ℂ. j acts as +1 on one and −1 on the other, so k = (i, −i). Then m² = k means m² = i in one copy and m² = −i in the other: on pairs, m is a pair of mirror-image spirals with equal stretch and opposite turn. On points the equal stretches cancel and m is a quarter-turn (below).

**The four square roots of k:**

- m = ±(1 + k)/√2. Check: (1 + 2k + k²)/2 = k. Then e^(θm) = e^(θ/√2)·e^(θk/√2): uniform growth with k-rotation.
- m = ±(i + j)/√2. Check: (i² + 2ij + j²)/2 = (−1 + 2k + 1)/2 = k. Then e^(θm) = e^(θi/√2)·e^(θj/√2): rotation by i combined with boost by j, elliptic and hyperbolic in equal parts.

### Class on pairs versus class on points

The tessarines cannot act faithfully on real pairs: a commutative algebra acting faithfully on ℝ² has dimension at most 2. They act on complex pairs: u + v·j (u, v complex, i inside them) acts as the matrix \[u v; v u\]. This is a representation (products go to products).

**Proved (Lean, `MotionClass.lean`):**

- **One axis.** All these matrices commute and share the eigenvectors (1, 1) and (1, −1), with eigenvalues z₊ = u + v and z₋ = u − v, the e₊ and e₋ components. On points the whole tessarine layer fixes ±1, so it is one commuting family (Section 7), and its class on points reads only the ratio z₊/z₋.
- **i is a scalar,** the identity on points. All of the i-rotation lives in the pair.
- **Every square root of k is a quarter-turn on points.** If x² = c·j for any nonzero c (every square root of k = i·j, at every scale, is such an x), then trace² = 2·det, so t = 2. Both m's above are covered; the √2 is a scale, which points never see.
- **On pairs the same element grows.** 1 + k has det 2 and (1 + k)⁴ = −4, the same −4 as four quarter-turns T(1, 1)⁴ under ⊗ (`FullTurn.lean`). The stretch Section 4 sees is real, but it is all scale, which is exactly what the point quotient removes.
- **The layer does contain loxodromic points:** 2 + i + k, where |z₊| ≠ |z₋|. A mirror pair of spirals with equal stretch is never one of them, since equal stretches cancel in z₊/z₋.

Consequences: t classifies points, and the m² = z table classifies pairs; the engine needs both and must say which one a statement is about. The commutative tessarine layer is a single axis, so it cannot produce the commutator residual of Section 7 on its own; that needs maps with different fixed points, outside the layer.

### The ε layer as differential

ε is a free infinitesimal, so every order is kept: f(x + ε) = f(x) + f′(x)·ε + f″(x)·ε²/2 + … The derivative is the ε coefficient. Truncating at ε² = 0 (the dual numbers) is a projection, used only for first-order work: the truncations form a tower … → ℝ\[ε\]/(ε³) → ℝ\[ε\]/(ε²) → ℝ whose inverse limit is the full power series in ε. These projections respect multiplication only on finite elements: with ω present, ω·ε² = ε in the free algebra but becomes ω·0 after truncation, so truncation is a readout for finite quantities only. Two kinds of nilpotency are kept apart: structural nilpotency (the shear generator N, whose square is the zero matrix by plain multiplication) carries the parabolic class, while ε² = 0 on a scalar is an imposed quotient.

Non-commutativity first appears at second order. For transformations X and Y,

e^(εX)·e^(εY)·e^(−εX)·e^(−εY) = 1 + ε²·\[X, Y\] + …

so the commutator, the phase residual of Section 7's working principles, is exactly what a first-order truncation erases. When two first-order zeros multiply into (0, 0), the information lost is this ε² term.

Under the first-order truncation (ε² = 0), the following holds:

Written out under the truncation, with ε commuting with i and j, elements have the form a + bε with a, b tessarines (the list 1, i, j, k, ε, εi, εj, εk); with ε free these are coefficients, not extra units. The four ε-elements are nilpotent ((εi)² = ε²i² = 0), and any product of two of them is 0. Every element is a + bε with a, b tessarines.

- **Derivatives (established: dual numbers; proved for polynomials with ε free, `Derivative.lean`).** f(x + ε) = f(x) + f′(x)·ε for smooth f. The ε coefficient is the derivative, which is forward-mode automatic differentiation. Product and chain rules come out of the arithmetic.
- **Generators.** εi, εj, εk and ε are the infinitesimal rotation, boost, k-rotation and scaling. Elements 1 + εX are infinitesimal transformations, so the ε layer holds the Lie algebra (tangent space) of the tessarine layer.
- **Structure.** The ε-elements form an ideal (the radical). Dividing it out returns the tessarines.
- **Effect on m.** No new square roots of k appear: (a + bε)² = a² + 2ab·ε = k forces b = 0. Nearby targets have nearby roots: k + εc has square root m + εc/(2m). And e^(θ(m + nε)) = e^(θm)·(1 + θnε).
- **Extensions.** ε^(n+1) = 0 gives derivatives up to order n; with ε free, every order is kept and the nth derivative is the coefficient of εⁿ (times n!). Higher derivatives come from higher orders of the one ε, not from further independent units. Smooth infinitesimal analysis (Kock–Lawvere axiom) is the theory built on the truncated case.

### Space: the tessarine as a spinor (3+1)

The route to 3+1 dimensions changes the object, not the number of entries in the pair: a single tessarine is already a complex pair. This is the working foundation for space; the rest of the mathematics is meant to align with it.

**One tessarine is a 2-spinor.** The j-split writes every tessarine as T = z₊·e₊ + z₋·e₋ with z₊, z₋ ordinary complex numbers. So T is a 2-component complex spinor (z₊, z₋), 4 real numbers, and its ratio z₊/z₋ is a point on the Riemann sphere: a direction in 3D. With polar angle θ and azimuth φ the ratio is e^(iφ)·cot(θ/2), so the half-angle (spinor) reading arises by itself here, while the real 2D pairs keep the full-angle (vector) reading.

**Its own multiplication is single-axis Lorentz motion.**

| Exponential | On (z₊, z₋) | On the sphere |
| --- | --- | --- |
| e^(θk) | (e^(iθ)z₊, e^(−iθ)z₋) | rotation by 2θ about the axis through 0 and ∞ |
| e^(θj) | (e^θ·z₊, e^(−θ)·z₋) | boost of rapidity 2θ along that axis |
| e^(θi) | (e^(iθ)z₊, e^(iθ)z₋) | none: an overall phase |

- k rotates and j boosts, both with the spinor half-angle; on points, the flow e^(θX) of an element X multiplies the ratio z₊/z₋ by e^(θ·(x₊ − x₋)), where x₊ and x₋ are X's two components, so only its j and k parts act. A flow is loxodromic about the axis only if it has both: e^(θ(a·j + b·k)) with a, b ≠ 0 multiplies the ratio by e^(2θ(a + ib)), for example (j + k)/√2, whose square is i. The square roots of k are not loxodromic flows: the flow of (1 + k)/√2 is a pure rotation and that of (i + j)/√2 a pure boost, and each root, taken as a single element, is a quarter-turn on points (see "Class on pairs versus class on points").
- i is the hidden overall phase: present in the unquotiented spinor, invisible in its direction (compare the hydrogen phase, Section 7). The i-circle and the k-circle share only −1, the spin-c gluing of Section 11.
- Generators: j and k suffice, since i = jk. Roles: k is the rotation unit, j the chirality split, and i the phase that acts the same on both halves.

**Proved (Lean, `Spinor.lean`), for single elements rather than flows.** Multiplying by x sends (z₊, z₋) to (x₊z₊, x₋z₋), so it scales the direction by ρ = x₊/x₋, and for every tessarine the class on points (t = trace²/det) is the class of ρ: the identity when ρ = 1, elliptic when |ρ| = 1 otherwise, hyperbolic when ρ is a positive real, loxodromic otherwise. i and every Gaussian scalar are the identity on directions. j and k are each a half-turn (ρ = −1): a flow e^(θk) passes through k at θ = π/2, a rotation by 2θ = π. a + c·k with c ≠ 0 is a rotation, its multiplier (a + ci)² up to a positive scale, so the direction turns by twice the angle of a + ci. a + c·j is a boost when 0 < |c| < |a|, the region a flow e^(θj) stays in; when |c| > |a| > 0 it is a boost composed with the half-turn j, loxodromic on points. A rotation times a boost is loxodromic, for example (1 + k)(2 + j) = 2 + i + j + 2k.

**Other axes need non-commuting composition.** Transformations that mix z₊ and z₋ are 2×2 complex matrices A, composed in order. As Möbius maps of the sphere these are the Lorentz transformations, classified by t = trace²/det exactly as in Section 3: rotations (elliptic), null rotations (parabolic), boosts (hyperbolic) and the generic boost-plus-rotation (loxodromic). Tessarine multiplication is one commuting family about one axis; a second axis is where non-commutativity begins (Section 7).

**Proved (Lean, `TwoAxes.lean`): round trips across two axes.** In spinor coordinates a tessarine x acts as diag(x₊, x₋), so the tessarine layer is the axis through 0 and ∞, and the round trip A·B·A⁻¹·B⁻¹ of two tessarines is a scalar, the identity on points. The inverse is taken as the adjugate, det A · A⁻¹, which is exact over the Gaussian integers and the same map on points. A second axis through ±1 carries the rotation \[1 i; i 1\] and the boost \[2 1; 1 2\]. With the rotation 1 + k and the boost 2 + j on the first axis:

| Round trip | Residual | t | Class |
| --- | --- | --- | --- |
| two elements on one axis | a scalar | 4 | identity |
| quarter turns about the two axes | \[2+2i −2−2i; 2−2i 2−2i\] | 1 | elliptic: a turn by 120° |
| boosts along the two axes | \[3 12; −4 11\] | 196/81 | elliptic: the Thomas–Wigner rotation, cos(φ/2) = 7/9 |
| a rotation about one, a boost along the other | \[8−2i −4+4i; −4−4i 8+2i\] | 64/9 | hyperbolic: a boost |

One axis leaves no residual and two axes do, as Section 7 requires of time read as a phase residual. A closed loop of boosts leaves a rotation, the Thomas–Wigner rotation of the established physics.

**Spacetime points (established; proved below in `Spacetime.lean`).** A spinor ψ gives the null 4-vector ψψ†, a light ray. General 4-vectors are the Hermitian matrices X = \[t + z, x − iy; x + iy, t − z\], with det X = t² − x² − y² − z², transformed by X ↦ A·X·A†. This generalizes the 2D squaring map (p, q) ↦ (2pq, q² − p²): spinors square to light rays.

**Proved (Lean, `Spacetime.lean`).** In doubled coordinates, so that everything stays integral, an event is the Hermitian matrix \[T + Z, X − iY; X + iY, T − Z\] with det = T² − X² − Y² − Z². A map A sends it to A·H·A†, which stays Hermitian and has its determinant multiplied by |det A|²: the Minkowski form is kept up to the unquotiented scale. ψψ† is Hermitian with determinant 0 and transforms as an event, (Aψ)(Aψ)† = A·ψψ†·A†. Its coordinates are T = |ψ₀|² + |ψ₁|², Z = |ψ₀|² − |ψ₁|², X + iY = 2ψ₁·conj(ψ₀), with T² = X² + Y² + Z². A real spinor (q, p) gives (q² + p², 2pq, 0, q² − p²), the 2D squaring map as the slice Y = 0. On events 1 + k is a quarter turn about Z, (T, X, Y, Z) ↦ 2·(T, Y, −X, Z), and 2 + j is the boost (T, Z) ↦ (5T + 4Z, 4T + 5Z) with X and Y tripled, scale 3: divided by 3, γ = 5/3 and Doppler factor 3.

**Scalars carry orders of magnitude.** ε and ω are scalars, not basis units: the algebra is the tessarines over rational functions of ε, 4-dimensional, with basis 1, i, j, k. A shared order in z₊ and z₋ is the spinor's scale (unquotiented, like an intensity); a difference in order puts the direction infinitesimally near a pole (z₊ \~ ε: near 0; z₊ \~ ω: near ∞). The poles are the shadows of those near-pole directions.

**Proved (Lean, `Orders.lean`).** On the real slice, with components any values of `Zero.lean`: scaling a spinor by s adds ord s to both orders and leaves the direction's order ord ψ₀ − ord ψ₁ unchanged; the direction ψ₀/ψ₁ has that order, so it is infinitesimal (near 0) when the order is positive and infinite (near ∞) when it is negative; and the light ray has T + Z = 2ψ₀², T − Z = 2ψ₁², X = 2ψ₀ψ₁ of orders 2·ord ψ₀, 2·ord ψ₁ and ord ψ₀ + ord ψ₁, so with direction order d > 0 the ray leans off the pole by an angle of order ε^d. For complex components, read by their leading terms c·εⁿ (c a Gaussian integer): a spinor's shadow is (0 : 1), (1 : 0) or (c₀ : c₁) as ψ₀ is of higher, lower or equal order; scaling by any term leaves the shadow, every finite tessarine commutes with taking shadows, and the boost with Doppler factor ω sends every direction not already near 0 to the pole ∞, the headlight effect of a boost at v → c. `Zero.lean` has real coefficients only, so complex components are not yet values of the zero layer.

**Larger version (proved below in `Dirac.lean`).** Taking each spinor component to be a full tessarine (8 real numbers) with transformation entries built from 1 and k makes one matrix act as A on the e₊ half and as its conjugate A* on the e₋ half. The halves are left- and right-handed Weyl spinors, with j as chirality (γ⁵).

**Proved (Lean, `Dirac.lean`).** With each component a full tessarine and the entries a + c·k, one matrix acts as A on the left half (the e₊ components) and as A* on the right half (the e₋ components). Since E·A* = (adj A)†·E with E = \[0, 1; −1, 0\] and adj A = det A·A⁻¹, the right half turned by E transforms by the inverse adjoint up to the scale conj(det A): the halves are a left-handed and a right-handed Weyl spinor. Multiplying by j fixes the left half and negates the right one and commutes with every transformation, so j is γ⁵, with 1 ± j annihilating one half each; i multiplies both halves by i (the vector phase) and k = i·j multiplies them by i and −i (the axial phase). Flipping j and k in every component swaps the halves and turns A into A*: parity exchanges the chiralities. The left current ψψ† transforms as an event; the right-handed one by H ↦ (adj A)†·H·adj A, which the adjugate, the mirror (T, X, Y, Z) ↦ (T, −X, −Y, −Z) on events, carries to the event action. The pairing of the right-handed Weyl spinor with the left half, as in a Dirac mass term, is multiplied by det A alone.

**Proved (Lean, `Clifford.lean`).** The Dirac matrices are built from tessarine operations alone: γ^μ ψ = j · (Γ_μ ⋆ conjJ ψ), with conjJ in every component (parity), a matrix Γ_μ = σ^μ·E with entries a + c·k, and multiplication by j (chirality). On the halves this is (L, R) ↦ (Γ_μ·R, −Γ_μ*·L), with Γ₀ = \[0, 1; −1, 0\], Γ₁ = \[−1, 0; 0, 1\], Γ₂ = \[i, 0; 0, i\], Γ₃ = \[0, 1; 1, 0\]. They satisfy the Clifford relation γ^μγ^ν + γ^νγ^μ = 2η^μν with η = diag(1, −1, −1, −1), for all sixteen pairs; i·γ⁰γ¹γ²γ³ = −j, so the tessarine j is γ⁵ up to the sign convention, and j anticommutes with every γ^μ. For an integer 4-momentum p, the Dirac operator p̸ = Σ p_μ γ^μ squares to the Minkowski form, p̸p̸ = p₀² − p₁² − p₂² − p₃²; p̸ψ = mψ for a nonzero spinor forces p·p = m², the mass shell; and (1, −j) solves γ⁰ψ = ψ, a particle at rest with mass 1.

**Proved (Lean, `Covariance.lean`).** The gammas are Lorentz covariant. A spinor transformation S = A⋆ has the exact stand-in S̃ = adj A⋆ for its inverse: S·S̃ multiplies every spinor by the tessarine det A, read as a + c·k. The Dirac operator reads the 4-momentum as an event, Σ p_μ Γ_μ = H(p)·E with H(p) Stage 3's event for p. For every A and every matrix H, S carries the gamma of H to the gamma of A·H·A†, so S·p̸·S̃ = q̸ whenever A·H(p)·A† = H(q): the gammas transform as a 4-vector under the Lorentz map of A, S·γ^μ·S⁻¹ = Λ^μ_ν γ^ν, with the scale |det A|². For the quarter turn 1 + k, p̸ goes to the slash of 2·(p₀, p₂, −p₁, p₃); for the boost 2 + j, to the slash of (5p₀ + 4p₃, 3p₁, 3p₂, 4p₀ + 5p₃). The Dirac equation therefore holds in every frame: if p̸ψ = mψ and A, with an integer determinant d, carries the event of p to that of q, then q̸(Sψ) = (d·m)(Sψ), the mass carrying the same scale d as q. Boosting the particle at rest (1, −j) by 2 + j gives a spinor that solves the Dirac equation with energy 5, momentum 4 along Z and mass 3, all integers, since 5² − 4² = 3².

**Proved (Lean, `Current.lean`).** The Dirac current is a 4-vector. For a tessarine spinor with halves L and R, the event J(ψ) = L·L† + R*·R*† is the sum of two light rays: the left half's, and that of the conjugated right half, which transforms by A because the right half transforms by A*. Defined by the gammas alone, the current is that event: ψ̄γ^μψ = ψ†γ⁰γ^μψ = tr(σ̄^μ·J(ψ)) for each μ, with σ̄ = (1, −σ₁, −σ₂, −σ₃). Under a spinor map, J(Sψ) = A·J(ψ)·A†, so the current transforms as a 4-vector under the Lorentz map of A, with the scale |det A|². Its Minkowski square is det J = |L₀R₁* − L₁R₀*|² ≥ 0, so the current is never spacelike, and a light ray when the halves are parallel. The particle at rest (1, −j) has J = event(2, 0, 0, 0), pure density; boosted by 2 + j it has J = event(10, 0, 0, 8), twice its momentum (5, 0, 0, 4), so the current flows along Z at 4/5, the particle's speed.

### Towers

A level-2 value is a/b + (c/d)·i with each term separately unquotiented.

- **Separate denominators give a torus.** Two independent scalings, (a, b) \~ λ(a, b) and (c, d) \~ μ(c, d), quotient to projective line × projective line, which is a torus. A common denominator, (ad + bc·i)/(bd), would quotient to the Riemann sphere instead.
- **Infinity per component.** The real part can be infinite (b = 0) while the imaginary part is finite. Each component has its own null cone, which is the justification for nesting.
- **Operations.** Multiplying by i sends (a/b, c/d) to (−c/d, a/b), exchanging the torus's two circle directions. Fraction addition and multiplication are compatible with rescaling representatives (denominators grow). The mediant still needs specific representatives.
- The second unit need not be i: j, ε or m give the same torus-shaped coordinates on the split-complex, dual or loxodromic numbers.

## Golden and Fibonacci structure

The Fibonacci recurrence is the founding example: its step matrix is loxodromic (t = −1), its square is the hyperbolic cat map, and its constants organize the geometry below. All items here are established mathematics or derived here and checked numerically.

### Constants and identities

- φ = (1 + √5)/2 ≈ 1.618 and ψ = (1 − √5)/2 ≈ −0.618, the roots of x² = x + 1. Also ψ = 1 − φ = −1/φ.
- Cassini: F(n+1)·F(n−1) − F(n)² = (−1)^n, the determinant of the nth power of \[1 1; 1 0\]. This is why adjacent Fibonacci numbers are coprime, and why A − I has determinant −1 in Section 6.
- Any sequence G(n+1) = G(n) + G(n−1) from (a, b) has gcd(G(n), G(n+1)) = gcd(a, b) for all n. The stronger gcd(F(m), F(n)) = F(gcd(m, n)) is special to the start 0, 1.
- φ^n = (L(n) + F(n)·√5)/2, with L the Lucas numbers. The irrational parts cancel in Binet's formula; φ is a Pisot number, so φ^n approaches L(n).
- Index of a Fibonacci number: n = round(log\_φ(F·√5)) for n ≥ 2. Test: x is Fibonacci exactly when 5x² + 4 or 5x² − 4 is a perfect square.

### Continuation and the spiral

F(x) = (φ^x − (−1)^x·φ^(−x)) / √5, with (−1)^x = e^(iπx) on the principal branch.

- The imaginary part is sin(πx)·φ^(−x)/√5, zero exactly at integers. The path crosses the real axis at every F(n), loops shrink for positive x and grow for negative x.
- The real part, (φ^x − cos(πx)·φ^(−x))/√5, is the usual real continuation. It is not unique; other branches (3π, 5π, …) agree at integers.
- No real-valued (−1)^x keeps the exponent law: f(1) = f(1/2)² ≥ 0 contradicts f(1) = −1. A real coordinate that keeps a group law is t = tan(πx/2), with composition t(x + y) = (t(x) + t(y)) / (1 − t(x)·t(y)), a Möbius map. Note this is the half-angle convention, unlike the engine's p/q = tan convention (Section 2).
- ln ψ = −ln φ + iπ(2k + 1). The real part is the shrink and the imaginary part the half-turn, which is the loxodromic split.

### Möbius fixed points

- The ratio map r ↦ 1 + 1/r (the Fibonacci matrix acting on F(n+1)/F(n)) has fixed points φ (attracting) and ψ (repelling). Iterating it is power iteration.
- Rotations about i and −i fix i and −i. The partner map x ↦ −1/x swaps φ and ψ and fixes i and −i.
- The eigenvectors (1, φ) and (1, ψ) are perpendicular: arctan φ − arctan ψ = 90°.

### Circles through i and −i

- Each circle through i and −i has center c on the real axis and radius √(c² + 1). The partner map sends each one to itself, so its points pair up as z and −1/z.
- Each circle meets the real axis in one pair with product −1, the roots of x² = s·x + 1 with s = 2c. These are the metallic means: s = 1 golden (φ, ψ), s = 2 silver (1 ± √2), s = 3 bronze.
- Every pair is the fixed-point pair of x ↦ s + 1/x, the step of a(n+1) = s·a(n) + a(n−1). Off the real axis, s is complex. i and −i are the self-paired degenerate cases (s = ±2i).
- The golden circle has center 1/2 and radius √5/2 and passes through φ, ψ, i, −i, 1 + i and 1 − i. Concyclicity follows from intersecting chords at the origin: |φ|·|ψ| = 1 = |i|·|−i|.

### The mediant quarter-turn

The mediant of z/1 with its partner written as −1/z is M(z) = (z − 1)/(z + 1).

- M fixes i and −i, and M(M(z)) = −1/z: M is a quarter-turn about i and −i. Its matrix \[1 −1; 1 1\] is multiplication by 1 − i on the vector q + ip (it would be 1 + i only under the other reading, p + iq).
- M preserves the pairing: M(−1/z) = −1/M(z).
- M sends the golden circle to the perpendicular circle with center −2 and radius √5, through φ⁻³ ≈ 0.236 and −φ³ ≈ −4.236 (s = −4; 2 + √5 = φ³ is the fourth metallic mean). In general the partner of the s circle is the −4/s circle.
- M has period 4: φ → φ⁻³ → ψ → −φ³ → φ. Iterated mediants produce only these two circles.
- Area ratio of a circle to its perpendicular partner: 4/s². Golden: 4. Silver: 1, so the silver circle and its partner are congruent mirror images.
- Overlap of the two golden-family circles: lens area = 5π/2 − (15/2)·arctan(1/φ) − 5/2 ≈ 1.2022, using arctan 2 = 2·arctan(1/φ).
- The two circles are exchanged by inversion in either of two bisecting circles: center 3, radius √10 (sends φ to −φ³) and center −1/3, radius √10/3 (sends φ to φ⁻³). Two mirrors 45° apart compose to M; 90° apart, to the partner map.

### The golden step

- The circle family repeats every 180°, so the evenly spreading step is 180°/φ² ≈ 68.75° (360°/φ² ≈ 137.5° when tracking one arc for a full trip around the tube in Section 6).
- A circle at half-angle θ crosses the real axis at cot θ and −tan θ. The golden circle has θ = arctan(1/φ). Each step adds 90°/φ² ≈ 34.38°.
- Without trig, intercepts step by x′ = (c·x − 1)/(x + c) with c = cot(34.38°) ≈ 1.4617: an elliptic Möbius map that never settles.

## Tori and 3-manifolds

The circles of Section 5 are slices of a 3D coordinate system made of nested tori, and gluing a torus to itself through each motion class gives one of three 3D geometries. All of this is established mathematics; the numerical tables were computed here.

### From bipolar to toroidal coordinates

- In the plane, the circles through i and −i (labeled by an angle σ) and the perpendicular circles around i and −i (labeled by τ = log(|z − i| / |z + i|)) are bipolar coordinates. σ is periodic and τ is a full real line, so the plane is a cylinder, capped by i and −i into the Riemann sphere.
- Spinning the picture about the real axis gives toroidal coordinates. i and −i sweep out a ring of radius 1. Constant τ gives nested tori around the ring; constant σ gives spheres through the ring. The drawn circles through i and −i are slices of those spheres, not cross-sections of the tori.
- Coordinates of a point (τ, σ, ϕ): distance from the axis ρ = sinh τ / (cosh τ − cos σ), height z = sin σ / (cosh τ − cos σ), and x = ρ·cos ϕ, y = ρ·sin ϕ.
- Each torus has R = coth τ and r = 1/sinh τ, so R/r = cosh τ and R² − r² = 1. Every ring-torus shape appears exactly once; horn tori appear only as the limit τ → 0 and spindle tori never. With moving and scaling, every round ring torus belongs to exactly one such family.
- The tori form a continuous family filling space minus the ring and the axis. Adding a point at infinity, space becomes the 3-sphere split into nested tori around two core circles (related to the Hopf fibration).
- σ is the angle around the tube, but equal steps in σ are not equal arc lengths; points crowd to the outer side on fat tori.

### The golden step on the tori

- A rotation about i and −i moves every point around the tube of every torus at once and never changes τ. It is elliptic.
- Changing the torus shape (moving in τ) is the job of hyperbolic maps with the same fixed points i and −i.
- Golden steps spread evenly around the tube. Each drawn circle has two arcs (inner and outer side), so 180° in the circle family is a half-turn around the tube.

### Algebraic coordinates on a torus

- tan(σ/2) and tan(ϕ/2) are points on two projective lines, and rotation in either angle is a Möbius map on that coordinate alone. Projective line × projective line embeds as the quadric x·w = y·z, which is a torus. This matches the tower construction of Section 4.
- Fibonacci lattices: points (k/F(n), k·F(n−1)/F(n) mod 1), k = 0 … F(n) − 1, are a standard way to spread points evenly on a torus (quasi-Monte Carlo), a discrete form of the golden winding.
- Elliptic curves are the classical algebraic coordinates on a complex torus, with addition built in (y² = 4x³ − g₂x − g₃ via the Weierstrass function).

### Torus bundles: one geometry per motion class

Gluing a torus to itself through a map (the mapping torus) gives a 3D space whose geometry depends only on how the map acts on the two basic loops (Thurston):

| Gluing map | Trace | Class | Geometry |
| --- | --- | --- | --- |
| Golden rotation (isotopic to the identity) | below 2 | elliptic | flat; the 3-torus T³ |
| Standard map (linear part \[1 1; 0 1\]) | 2 | parabolic | Nil (Heisenberg) |
| Cat map \[2 1; 1 1\] | 3 | hyperbolic | Sol |

- The golden-winding T³ (tube angle, hole angle, time) carries a straight line of golden slope that never closes: a Kronecker flow.
- The standard map's sin term does not change its loops, so its space stays Nil for every K. Raising K adds chaotic motion inside the same space.
- Gluing with the Fibonacci matrix itself (det −1) gives a non-orientable bundle whose double cover is the cat-map Sol manifold.

### The cat-map Sol manifold

- **Geometry.** ds² = e^(2z)·dx² + e^(−2z)·dy² + dz². With x along the stretch direction (slope 1/φ) and y along the squeeze direction (slope −φ), one loop is a climb of 2·ln φ in z. Sol has no rotational symmetry at any point.
- **Homology.** A − I = \[1 1; 1 0\], the Fibonacci matrix, with determinant −1, so H₁ = ℤ.
- **Covers.** The k-fold cover is glued by A^k. Its H₁ is ℤ plus a finite part from A^k − I (Smith normal form, computed here):

| k | Finite part of H₁ | Order = L(2k) − 2 |
| --- | --- | --- |
| 1 | trivial | 1 |
| 2 | ℤ/5 | 5 |
| 3 | ℤ/4 ⊕ ℤ/4 | 16 |
| 4 | ℤ/3 ⊕ ℤ/15 | 45 |
| 5 | ℤ/11 ⊕ ℤ/11 | 121 |
| 6 | ℤ/8 ⊕ ℤ/40 | 320 |
| 7 | ℤ/29 ⊕ ℤ/29 | 841 |

Pattern: odd k gives (ℤ/L(k))² and even k gives ℤ/F(k) ⊕ ℤ/5F(k). The orders count the fixed points of A^k on the torus.

### The cat map as a scrambler

- It is a pure permutation of points (no values are combined), not a convolution. A convolution multiplies each Fourier mode in place; the cat map moves wavevectors outward by about φ² per step.
- Kolmogorov–Sinai entropy (a dynamical mixing rate, not thermodynamic entropy): 2·ln φ ≈ 0.962 nats (about 1.39 bits) per step, uniform over the torus.
- On an N×N grid it cycles back after half the Pisano period (computed here): N = 100 → 150 steps, 101 → 25, 128 → 96, 256 → 192.
- The quantum cat map is a standard model of information scrambling in quantum chaos.

## Engine design

The engine's state is a motion element of the unit algebra; its ε part carries velocity and the tangent map, and every step is area-preserving. This section collects the design requirements that follow, with the physics each one reaches.

### State and physics regimes

- **State.** A body's configuration is a motion element (tessarine layer). Its ε part is the velocity or generator. Pushing the ε part through a step yields the step's Jacobian at no extra cost.
- **Newtonian and relativistic in one algebra (established).** A Galilean boost, x′ = x − vt, is a shear (parabolic, ε-type). A Lorentz boost is hyperbolic (j-type). Letting the speed of light go to infinity turns the second into the first (a Lie algebra contraction). The choice of unit selects the physics.
- **Other motions.** Rotations are i-type, scalings and spirals are m-type on pairs, and the null cone handles degenerate (collapsing) maps. On points an m-type motion is a quarter-turn; its spiral is scale (Section 4).

### Symplectic stepping and chaos

- Steps should be symplectic: they preserve phase-space area, like the det-1 cat map. Symplectic integrators keep motion near its invariant tori instead of drifting off them.
- **The standard map is a symplectic Euler step (established).** p′ = p + K·sin θ, θ′ = θ + p′ is a kicked rotor with kick strength K. Read conventionally it is one symplectic Euler step for a pendulum with K = (time step)² × g/L, so its phase portrait also shows what a growing time step does to a conventional simulation.
- **KAM breakup (established).** Small K: invariant tori everywhere. As K grows, tori break into chaos; the last to break is the golden torus (winding ratio from φ), at K ≈ 0.9716 (Greene, via the Fibonacci approximants 1/2, 2/3, 3/5, 5/8, …). At the threshold the golden curve is self-similar under Fibonacci-step zooms (MacKay's renormalization).
- **Islands.** The fixed point at θ = π, p = 0 has linearization \[1 − K, 1; −K, 1\], trace 2 − K: elliptic for 0 < K < 4, so its island survives until K = 4. The point θ = 0 has trace 2 + K and is hyperbolic from the start. Islands nest within islands; chaotic orbits stick near island edges. Whether the chaotic region has positive area for any K is an open problem.
- **Why the map looks digital.** A map is a stroboscopic sample (Poincaré section) of continuous motion, so dots slide and clump like wagon-wheel aliasing as K changes. The discreteness is essential: 2D continuous flows cannot be chaotic (Poincaré–Bendixson). The map is a slice of a 3D flow on its mapping torus.

### The ε layer as chaos detector

- **Proved (Lean, `Derivative.lean`), for polynomial kicks:** the ε part after n steps is the product of the steps' Jacobians applied to the starting ε part, and that product has determinant 1. The standard map's kick is a sine, which is not covered.
- The tangent map from the ε part gives the finite-time Lyapunov exponent for free each step. That is a built-in chaos detector that sorts regions into regular and chaotic. In conventional-integrator use it can also drive step-size control.
- The same derivatives give local error estimates.
- Reference rates for calibrating estimators (via Pesin's formula, dynamical entropy = positive Lyapunov exponent; not thermodynamic entropy): cat map exactly 2·ln φ ≈ 0.962 per step everywhere; standard map approximately ln(K/2) at large K (Chirikov), but not known rigorously.

### A primitive process, not an approximation

- **The engine is the process.** Steps (transformations applied in order) are primitive, and time is the residual they accumulate. There is no underlying continuous time that the steps approximate: real numbers are not real.
- **Arithmetic is exact.** Pairs over the integers or rationals, with ε (and ω = 1/ε) as a formal variable. There is no rounding, so floating-point error and shadowing arguments do not apply. The cost to watch is growth in denominators and ε-orders over long runs.
- **Step strength is physics.** What can vary is the size of each transformation (the ε in e^(εX)), and it is part of the model, not a numerical knob. The KAM picture describes regimes of step strength, not approximation error.
- **Shortcuts are out of scope.** Order of application is a flat loop with no generally applicable shortcuts (a general shortcut would solve the halting problem). A safe shortcut needs a proof that it equals stepping, which means dependent types; any such proofs live in Lean as separate lemmas.
- **Conventional use.** When the algebra is used to approximate a continuous model, standard practice applies: symplectic integrators, and Sundman or Poincaré time transformations to adapt the step without breaking symplecticity. That is a separate mode, not the engine.

### Dissipation: analogies only

These are analogies to keep in view, not claims about the engine.

- **Tori and mixing.** Established: harmonic systems move on invariant tori, one angle per mode (Liouville–Arnold), and real lattices need anharmonic coupling to thermalize. Analogy: the engine's elliptic motions resemble the non-dissipating case and its hyperbolic mixing resembles one ingredient of dissipation. Physical dissipation also needs many degrees of freedom, coarse-graining and statistics, which the motion classes do not supply, so no general correspondence is claimed.
- **Finer scales.** The cat map pushes wavevectors outward, and thermalization also moves energy toward short wavelengths. The cat map is linear and has no energy, so this is a picture, not a model.
- **Wrap-around.** Established: a lattice's wavevectors live on a torus (the Brillouin zone), and umklapp scattering, which wraps around it, is a main source of thermal resistance in crystals. Whether wrap-around in the engine has any thermodynamic meaning is open.
- **Recurrence.** The Fermi–Pasta–Ulam chain nearly returned to its start, and a finite cat-map grid returns exactly after half a Pisano period. Both show finite systems returning, but the mechanisms differ: near-integrability for FPU, a finite permutation for the cat map.

### Fluids

- **Velocity field.** One unquotiented pair per point is a velocity field: the quotient gives the streamline slope and the pair keeps the speed.
- **Incompressible flow = det-1 flow maps (established).** Arnold (1966): Euler's equations for an ideal fluid describe geodesics in the group of volume-preserving maps.
- **Compressible flow = det as density.** For a small blob, density now = density at start / det. The unquotiented layer keeps the determinant, so compressibility lives exactly in what the quotient would discard. Symplectic stepping still applies, because it preserves phase-space volume (positions and momenta), not physical volume.
- **Chaotic advection (established).** A periodically stirred 2D flow (e.g. Aref's blinking vortex) has tracer snapshots that look like the standard map: mixing regions around islands that never mix.
- **Methods that fit.** Incompressible: vortex methods; 2D point vortices are an exact Hamiltonian system with incompressibility built in and no pressure solve. Compressible: smoothed particle hydrodynamics (SPH), which has variational and symplectic formulations and relativistic versions. Pressure comes from a local equation of state; steps are limited by the sound speed (the CFL condition).
- **Still needed.** A pressure solve (incompressible), viscosity (real dissipation, breaks det 1; the ε layer supplies the derivatives), and the many-scale energy cascade of turbulence.

### Working principles

- **Operational semantics.** The engine evaluates processes in the order they occur; the universe does not rewrite terms. Algebraic laws such as distributivity are rewrites of descriptions, kept as conditional lemmas, not definitions.
- **Observables are invariant under change of description.** Observers in different frames, bases or coordinates write different expressions for one process, and measurable results must agree. That invariance, not the full ring axioms, is what to prove. By Noether's theorem each such symmetry gives a conserved quantity.
- **Laws and symmetries are quotients.** A law identifies expression trees (commutativity is the free algebra with xy = yx imposed); a symmetry identifies descriptions. Observables are functions on the quotient. A quotient fails at points with extra symmetry, such as the pair (0, 0) or a cone point, and there the engine keeps the unquotiented form.
- **Time is accumulated phase residual of non-commuting transformations.** Commutative cancellation leaves nothing; a non-commuting round trip leaves ε²·\[X, Y\] (Section 4). Time therefore lives in the commutator subgroup, the part abelianization forgets, and the commutative tessarine layer is timeless on its own. Related established ideas: holonomy and Berry phase; Thomas–Wigner rotation (two boosts in different directions give a boost plus a rotation); fields as loop residuals (Aharonov–Bohm). The closest existing proposal, Connes and Rovelli's thermal time hypothesis, is speculative.
- **Gravity as time dilation, in the Newtonian limit.** In weak fields dτ = (1 + Φ/c²)·dt, and Newtonian gravity follows from the gradient in clock rate. In the engine the clock rate would have to emerge from accumulated residuals rather than be set by hand; that is a hypothesis, not yet a mechanism. The conventional parallel: Sundman time was invented for Kepler orbits, and Levi-Civita regularization combines the spinor-to-vector squaring map of Section 2 (z = w²) with dt = |z|·ds and turns 2D Kepler motion into a harmonic oscillator, a rotation in spinor coordinates; Kustaanheimo–Stiefel does the same in 3D with 4-component spinors.
- **Limits of that picture.** Light bending needs spatial curvature as well as time dilation. In 2+1 dimensions general relativity has no gravitational waves and no local field. Einstein's equations would have to be added, as Maxwell's would.
- **Non-commutativity is the default; commutativity is a quotient.** Composing operations is non-commutative unless proven otherwise. Taking actions on pairs as primitive, the composition rule (the matrix product) is computed, not defined, so its non-commutativity is derived from order of application. Written as an algebra-first object, the same table (2×2 matrices are split-quaternions in an idempotent basis) would be a stipulation, as Hamilton's relations are. A second derivation: assuming only v² = |v|², perpendicular unit vectors satisfy (e₁ + e₂)² = 2 by Pythagoras, which forces e₁e₂ = −e₂e₁ (Clifford).
- **A residual zero forces a law to give.** With additive identity and distributivity, 0·x = (0 + 0)·x = 0·x + 0·x, so 0·x = 0. A zero that leaves a residual (0·x = εx) therefore requires dropping distributivity or additive cancellation somewhere. The engine drops distributivity at exact cancellations, the minimal break this proof points to.

### Where non-commutativity lives

Two Möbius maps other than the identity commute exactly when they have the same fixed points, except for a pair of half-turns each of which swaps the other's fixed points (established). Multiplication by any element of one quadratic ring acts on pairs with the same fixed points, the ring's axis, so each ring is a commuting family:

| Ring (channel) | Multiplication by g | Fixed points (axis) |
| --- | --- | --- |
| Gaussian (⊗) | x ↦ −1/x | ±i |
| Eisenstein (eis) | x ↦ (x − 1)/x | e^(±iπ/3) |
| Split-complex | x ↦ 1/x | ±1 |
| Golden ℤ\[φ\] | x ↦ 1 + 1/x | φ, ψ |
| Dual, through its units 1 + n·g | x ↦ x + n | ∞ (double) |
| Tessarines u + v·j, on complex pairs | \[u v; v u\] | ±1 (proved, `MotionClass.lean`) |

- **Commutative by construction:** the scalars (ε, ω), the unit algebra, and everything within one ring or one axis.
- **Non-commutative:** composing transformations with different fixed points, whether across channels (⊗ then eis) or across motions (a rotation about ±i then the Fibonacci step about φ and ψ).
- **Not a source in the engine:** Clifford's derivation (v² = |v|²) explains anticommutation but is not a mechanism the engine uses.
- **Consequences.** The golden step and the mediant quarter-turn share the axis ±i, so they commute and leave no residual. A nonzero residual ε²·\[X, Y\], and so time in this framework, needs at least two distinct axes. The two-channel answer to color placement (Section 11) works because ⊗ and eis have different axes.

### Speculative notes (not load-bearing)

- Phase analogy: a hydrogen atom in a definite energy state carries no record of its age. Its overall phase e^(−iEt/ħ) grows but is unobservable, while relative phases between levels are measurable (atomic clocks, the 1.42 GHz hydrogen maser). Candidate rule: no observable depends on an overall phase, only on relative phases.
- Two notes in an earlier draft rested on a free ⊥ (a count of unresolved 0/0's as a candidate monotone quantity, and ⊥ as a hidden variable). They were dropped with ⊥ (Section 2).

## Problem statement: electromagnetism

The local electromagnetic field already fits the algebra as a loxodromic Lorentz generator; the open problem is whether the charge side comes from the same pairs. The working hypothesis is that the Z2 inside the Eisenstein Z6 is the spinor sign.

### The field side (established)

- The proper Lorentz group is the group of complex Möbius maps of the celestial sphere. A loxodromic Lorentz transformation is a boost and a rotation about the same axis.
- An electromagnetic field acts on a charge's 4-velocity as an infinitesimal Lorentz transformation: du/dτ = (q/m)·F·u. E generates boosts and B generates rotations.
- With the Riemann–Silberstein vector F = E + iB, the invariant F² = (E² − B²) + 2i·(E·B) plays the role of z in m² = z (Section 4):

| F² | Field type | Class |
| --- | --- | --- |
| positive real (E dominant, E ⊥ B) | electric-like | hyperbolic |
| negative real (B dominant, E ⊥ B) | magnetic-like | elliptic |
| zero (E ⊥ B, equal size) | null: radiation, light | parabolic |
| not real (E·B ≠ 0) | generic | loxodromic |

- A charge in parallel E and B moves on an accelerating helix, the physical loxodromic spiral.
- **Not derived:** Maxwell's equations (propagation, sources), gauge potentials, and the values charges take. These need a field over spacetime with its own dynamics.

### The charge side (prior Lean work)

From earlier formal work on pairs T(p, q) = q + p·ζ₃, where ζ₃ is the Eisenstein generator (the pair (1, 0) read under eis, Section 2):

- **Center.lean:** the Eisenstein unit group is cyclic of order 6, generated by T(1, 1). It splits as Z3 × Z2, matched to the color and isospin centers, with Standard Model field assignments checked by decide.
- **Triality.lean:** reduction mod (1 − ζ₃) is a ring homomorphism to ZMod 3 (color triality). T(1, 1) is light-like under the split product and is also the probe that reads off triality.
- **Vertex.lean:** a vertex type whose constructor requires Z6 neutrality, so charge-violating processes cannot be represented.

Established context: the Standard Model gauge group is (SU(3) × SU(2) × U(1)) / Z6, because a Z6 subgroup acts trivially on every known particle. This is the formal reason quark charges come in thirds aligned with color. The Standard Model does not explain it; grand unification is one proposed explanation.

The force on a particle is charge (internal) times field (spacetime generator). The same element, T(1, 1), appears on both sides: light-like on the spacetime side and the triality probe on the charge side.

### Constraints and the allowed route

- **Coleman–Mandula (established):** in 4D quantum field theory, continuous spacetime and internal symmetries combine only trivially. Known loopholes: supersymmetry, conformal symmetry, lower dimensions, and discrete structure.
- **The discrete route already exists.** Pairs read as two-component spinors are exactly the homogeneous coordinates of the celestial sphere. A full 360° rotation acts as −1 on spinors: fermion parity (−1)^F, the Lorentz group's own Z2. The Standard Model admits a Spin-Z4 structure, (Spin × Z4)/Z2 with the Z2 identified with (−1)^F, built using a combination X of hypercharge and B − L ([Dai–Freed anomalies in particle physics](https://arxiv.org/pdf/1808.00009)). Gauging B − L also works, since all fermions have odd B − L charge, giving a spin-c structure ([Global anomalies in the Standard Model(s) and Beyond](https://arxiv.org/pdf/1910.11277)).

### Hypothesis H1

Revised form (H1′): the Eisenstein unit 1 + ζ₃ = T(1, 1) acts on each field as (1 + ζ₃)^(3(B − L)). Its Z3 part, 3(B − L) mod 3, is color triality. Its Z2 part, 3(B − L) mod 2, is fermion parity: the element (1 + ζ₃)³ = −1, the same −1 as the spinor sign from a full rotation. The algebraic identification is automatic, because −1 is the only nontrivial scalar unit and the projective quotient kills exactly ±1 (Section 2). The physical content is the assignment through 3(B − L). The original form, with the Z2 taken as the SU(2) isospin center, fails on paper (Section 11, pre-Lean checks).

Two cautions come with it:

- **Representation.** Pairs need no single reading; a quantity's transformation law decides it (Section 2). A full physical rotation gives +1 under the vector law and −1 under the spinor law. H1 claims that T(1, 1)³ equals the 2π rotation acting under the spinor law, the law fermion-type quantities carry.
- **Extra charge.** The published constructions need B − L or X in addition to the plain gauge center, and H1′ uses B − L directly. The open question becomes where 3(B − L) comes from in the pairs.

**Status (Lean).** All three H1 steps of Section 11 are proved: Step 1 in `FullTurn.lean`, Step 3 in `SpinSign.lean`, and Step 2 in `FullTurn.lean` for one embedding (separate ⊗ and eis channels on the same pairs). These check consistency; they do not derive the assignment. Step 2 in particular is automatic: −1 is one map in every product channel. The source of 3(B − L) is derived in `Anomaly.lean` and `VectorLike.lean` (Section 8): anomaly cancellation leaves the lattice of 6Y and T, and a charge conserved on massive fermions is vector-like, leaving the multiples of 3(B − L).

On coincidences: T(1, 1) is the simplest nonzero element, and Z2, Z3 and Z6 appear everywhere, so some matches will be accidental. Each match stays a hypothesis until a theorem forces it without the target being put in by hand.

### Next step: coupling the Dirac equation

With a covariant Dirac equation in hand (`Clifford.lean`, `Covariance.lean`), the route to electromagnetism is gauge coupling. Status labels per item.

- **Minimal coupling (established).** Replace p_μ by p_μ − q·A_μ. A gauge transformation multiplies ψ by a phase e^(iqα) and shifts A by the change in α, leaving the coupled equation unchanged.
- **Which phase (derived, from `Dirac.lean`).** i multiplies both Weyl halves by i (the vector phase) and is invisible on points; k multiplies them by i and −i (the axial phase). The electromagnetic gauge phase, which treats left and right alike, is the i-circle.
- **A lead for 3(B − L) (hypothesis).** B − L is vector-like (the same on left- and right-handed fields), so its phase also lives on the i-circle, where an integer label 3(B − L) would act as a power of the vector phase, matching (1 + ζ₃)^(3(B − L)) on the Eisenstein side. Hypercharge is chiral (different on left and right), so it needs both i and k.
- **Discretization (established prior art).** Lattice gauge theory (Wilson) puts phases on the links between sites, and the field strength is the phase residual around a smallest loop (a plaquette). That fits the engine's primitive steps and its reading of fields and time as loop residuals. With link phases restricted to Gaussian or Eisenstein units, the gauge group is Z4 or Z6, discrete gauge theories that are also established.
- **Lean target.** A lattice Dirac operator with Z4 or Z6 link phases that is exactly gauge invariant, with the plaquette residual as its field strength.

**Proved (Lean, `Gauge.lean`), for Z4.** On the integer lattice ℤ⁴, with a tessarine spinor at each site and a Gaussian unit on each link, the lattice Dirac operator (D_U ψ)(x) = Σ_μ γ^μ (U_μ(x)·ψ(x + e_μ) − U_μ(x − e_μ)*·ψ(x − e_μ)), built from the gammas of `Clifford.lean`, is exactly gauge invariant: for any unit g(x) at every site, ψ ↦ g·ψ with U_μ(x) ↦ g(x)·U_μ(x)·g(x + e_μ)* gives D_U′(ψ′) = g·D_U(ψ) site by site, with or without a mass term. It works because every γ^μ commutes with the vector phase i, which acts the same on both halves. The plaquette, the product of the link phases around a unit square, is gauge invariant: the field strength as the residual of the smallest round trip. A uniform magnetic field exists in integers: with U₂(x) = i^(x₁) and all other links 1, every plaquette in the (1, 2) plane is i, a quarter turn of phase per square, and this field is no gauge transform of the empty one. Not covered: Z6, which needs the Eisenstein integers as a different scalar ring; the continuum limit; and the doublers of the naive operator.

**Proved (Lean, `Charge12.lean`): charges over Z12.** ℤ\[ζ₁₂\], written as Eisenstein integers with Gaussian coefficients, holds the Gaussian Z4 and the Eisenstein Z6 as subgroups meeting in ±1; together they give all twelve roots of unity. With ζ = −i·ω: ζ² = 1 + ζ₃ = T(1, 1), ζ³ = i (the vector phase of `Gauge.lean`), ζ⁴ = ω (color's center) and ζ⁶ = −1 (the spinor sign). A search over every charge α·3(B − L) + β·6Y mod 12 (144 combinations) asks for the sixth power to be fermion parity and the fourth to be triality. Then the Z4 part can act on a Dirac fermion's halves in two ways, and each has exactly one charge:

- **Vector-like** (the same on left and right, as i acts): only 3(B − L), up to the choice of i or −i. The field's unit ζ^(3(B − L)) squares to its H1′ unit (1 + ζ₃)^(3(B − L)), and cubes to i^(3(B − L)), which is i on every fermion and 1 on every boson, because 3(B − L) ≡ 1 mod 4 on quarks (1) and leptons (−3) alike.
- **Axial** (i on left-handed, −i on right-handed, as the tessarine k acts): only X = 5(B − L) − 4Y, the Z4 of the Standard Model's Spin-Z4 structure. The Higgs gets ζ⁶, the two units a mass term moves, and every Yukawa coupling is neutral.

Both Z4 parts square to the spinor sign: i² = k² = −1 on every fermion. Input, not result: the Standard Model table, and the search runs inside the span of 3(B − L) and 6Y, so B − L is offered as a candidate rather than produced. What is derived is that the conditions leave one vector-like and one axial Z12 charge in that span. (`Anomaly.lean` below derives the span.)

**Proved (Lean, `Lattice12.lean`): the lattice with Z12 link phases.** A spinor over ℤ\[ζ₁₂\] is a pair ψ₀ + ψ₁·ω of tessarine spinors. The gammas act on each part and commute with every scalar a + b·ω, so the lattice Dirac operator of `Gauge.lean` carries over with links in Z12. It is exactly gauge invariant, with and without mass. Charges enter through powers: a field of charge q hops with U^q, transforms by g^q when the links are gauged by g, and stays exactly covariant, so a quark (q = 1) and a lepton (q = −3 ≡ 9) sit on one link field. Plaquettes are gauge invariant, and a field of charge q sees the plaquette's q-th power. The field U₂(x) = ζ^(x₁) has plaquette ζ, a flux of 30° a square. A quark sees ζ, a lepton ζ⁹ = −i and a boson nothing. No Gaussian link field is gauge equivalent to it, even under Z12 transformations, since Z4 plaquettes are Gaussian and ζ is not: the flux quantum is a third of `Gauge.lean`'s. On Gaussian links the Z12 operator is `Gauge.lean`'s on each part.

**Proved (Lean, `Axial12.lean`): the axial charge on the lattice.** Let each Gaussian coefficient act as the tessarine does, c on the left half and c* on the right, as k does with c = i. Then a + b·ω multiplies the left half by itself and the right half by σ(a + b·ω) = a* + b*·ω, where σ is the automorphism of ℤ\[ζ₁₂\] that conjugates i and fixes ω. Since σ(ζ) = ζ⁷, a left half at ζ^q has a right half at ζ^(7q): exactly the pattern of X in `Charge12.lean`, pair by pair. The gammas swap the halves, so they conjugate an axial scalar, γ(z·ψ) = σ(z)·γψ. With the links acting axially and gauged by the ordinary rule U ↦ g·U·g*, the lattice Dirac operator is exactly covariant: D_U′(g·ψ) = σ(g)·D_U(ψ). The massless equation is invariant, the plaquettes are those of `Lattice12.lean`, and every charge q couples through U^q. A bare mass breaks it: under the axial i, m would have to become −m. A Higgs field restores it: with a Yukawa term φ·ψ and φ ↦ σ(g)·φ·g*, the massive operator is exactly covariant. Under the axial generator ζ the Higgs picks up σ(ζ)·ζ* = ζ⁶ = −1, the Higgs charge 6 of `Charge12.lean`, and under ω, triality, it picks up nothing.

**Proved (Lean, `Doublers.lean`): the doublers.** The naive operator's symmetric difference cannot see a field that alternates in sign along an axis, a particle at momentum π instead of 0. On the free lattice every field with ψ(x + e_μ) = ψ(x − e_μ) is a zero mode, so each of the 16 patterns (−1)^(n·x), n ∈ {0, π}⁴, times any constant spinor solves the equation, where the continuum has one. The doubling symmetry S_μψ(x) = (−1)^(x_μ)·γ^μγ⁵·ψ(x) commutes with the operator for every Z12 link field, since γ^μγ⁵ anticommutes with γ^μ alone and the sign undoes that. S_μ swaps the halves, so the doublers alternate in chirality. With axial links, S_μ carries a solution on σ(U) to one on U: the doublers feel the axial phase conjugated, i ↦ −i, with triality unchanged. Half the 16 species carry X and half −X, so the naive lattice cannot hold one chiral species: the Nielsen–Ninomiya theorem for this operator, in integers. The Wilson term W = Σ_μ (2ψ(x) − Uψ(x + e_μ) − U*ψ(x − e_μ)) gives the doubler with k momenta at π the mass 4k and leaves k = 0 massless: masses 0, 4, 8, 12, 16 for 1, 4, 6, 4, 1 species. W is gauge covariant by g, vector and axial alike, while the axial Dirac operator is covariant by σ(g), so lifting the doublers this way breaks the axial Z4, as a bare mass does, and keeps triality.

**Proved (Lean, `GinspargWilson.lean`): the Ginsparg–Wilson relation.** The relation γ⁵D + Dγ⁵ = Dγ⁵D is a ring identity: in any ring, if g² = 1 and ε² = 1, then D = 1 + g·ε satisfies it, and Lüscher's chirality ĝ = g(1 − D) equals −ε, is an involution, and gives gD + Dĝ = 0, an exact lattice chiral symmetry of ψ̄Dψ. The gammas of `Clifford.lean`, written as 4×4 Gaussian matrices on the halves (L, R), give Euclidean gammas γ⁰ and i·γᵏ. In momentum space the free Wilson operator D_W = w + i Σ s_μ γ_E^μ (s = sin p, w = Σ(1 − cos p) − 1, scaled to integers) breaks chirality by exactly 2w·γ⁵. But H = γ⁵D_W squares to the scalar Σ s² + w², so the overlap D = 1 + γ⁵·sign(H) is exact in integers wherever that scalar is a perfect square r², with r·D = r + D_W. At the 16 corners the overlap is exactly 0 at p = 0, a massless fermion, and exactly 2 at every doubler: the doublers are lifted and the chiral symmetry is kept. Along an axis the square root is exact at every Pythagorean momentum (sin, cos) = (S/R, C/R), since S² + C² = R² is the condition itself; (4, 3, 5) is checked. Not covered: the overlap in a gauge field, where H² is no longer a scalar and its square root is exact only in special backgrounds; the index theorem; the continuum limit.

**Proved (Lean, `Anomaly.lean`): where 3(B − L) comes from.** Take one generation with its colors and doublets and a right-handed neutrino, and require a gauged charge to be free of anomalies, the established consistency condition; no charge value is input. The four conditions linear in the charge (color², isospin², gravity², hypercharge²) hold exactly on the integer lattice spanned by 6Y and T = (3(B − L) − 6Y)/3, and the two nonlinear conditions then hold on the whole lattice. That lattice is the span `Charge12.lean` assumed. Two directions in it are special:

- **Vector-like.** A charge that is the same on both halves of every Dirac fermion cancels every anomaly but isospin², and isospin² forces the lepton charge to be −3 times the quark charge. The vector-like charges are exactly the multiples of 3(B − L): quark 1, lepton −3, the 3 being the number of colors.
- **Majorana.** Allowing a Majorana mass for ν_R leaves exactly the multiples of 6Y, the known quantization of hypercharge.

With N colors the vector-like generator is quark 1, lepton −N. Its sign is fermion parity on every field exactly when N is odd, its value mod N is always N-ality, and Z_{2N} splits as parity × N-ality exactly when N is odd. For N = 3 this is Z6, the Eisenstein units, with T(1, 1) on quarks and −1 on leptons. The vector phase i^(3(B − L)) is i on every fermion exactly when N ≡ 3 mod 4. Over the derived lattice, `Charge12.lean`'s Z12 search gives the same two answers, now each a single lattice point up to the choice of i or −i: 6Y + 3T = 3(B − L) vector-like, and 6Y + 9T = X axial. H1′'s readings, triality mod 3 and fermion parity mod 2, now follow from the matter content rather than being checked against it.

**Proved (Lean, `VectorLike.lean`): why the charge is vector-like.** A tessarine x = u + v·j acts on the left half by u + v and on the right by u − v, the same exactly when v = 0, when x is Gaussian. The gammas conjugate a tessarine, γ(x·ψ) = conjJ(x)·γψ, so without mass every tessarine maps solutions of p̸ψ = 0 to solutions, the axial k included. With mass only the Gaussian ones do: x keeps every solution of p̸ψ = mψ a solution exactly when it has no j-part, and k turns the particle at rest into a solution of mass −1. Triality's phase is vector-like in any case: on spinors over ℤ\[ζ₁₂\] the vector and axial actions agree on ω, since σ(ω) = ω, so only the Gaussian part of a phase can tell the halves apart. On the anomaly-free lattice, vector-like, Higgs-neutral and a multiple of 3(B − L) are one condition. The chain is now: anomaly cancellation gives the lattice of 6Y and T; a charge that is a symmetry of massive fermions acts by a Gaussian tessarine, the same on both halves; that leaves the multiples of 3(B − L), whose sign is fermion parity and whose value mod 3 is triality because there are 3 colors. Input, not result: the matter content, anomaly cancellation, and that the charge is an exact symmetry of massive fermions, conserved however they get their mass. Hypercharge is not, since the Higgs breaks it.

**Proved (Lean, `Index2D.lean`): the overlap index in a gauge field, exactly, in 2D.** The overlap's square root is not exact in a gauge field, but its index does not need it: by the overlap index theorem (established, cited) the index is −½ Tr sign(H), half the signature of H = γ⁵D_W, and a signature is exact in integers. A basis of vectors pairwise orthogonal for H, with norms of nonzero real part, fixes it; the signature is unique because a positive definite and a negative definite subspace meet only in 0, the part of Sylvester's law the index needs, proved for any form without eigenvalues. A 2D Dirac spinor is one tessarine: γ⁵ = j, γ¹ swaps the halves as conjJ does, γ² swaps them with phases ∓i. On the 3 × 4 torus with ℤ[ζ₁₂] links, the background has plaquette ζ on every square, 360° in all: one flux quantum. A field of charge q hops with U^q and sees ζ^q on every square. For q = 0, 1, 2, 3, 9 ≡ −3 and 11 ≡ −1, H has signature (12 + Q, 12 − Q) with Q = 0, 1, 2, 3, −3, −1, the topological charge each sees: the index theorem, exactly, each a 24-vector certificate over ℤ[ζ₁₂] checked in the kernel, with signs of m − r√3 decided in integers. So the index is linear in the charge, and for Weyl fermions of chirality χ, Σ χ·q·index(q) = Σ χ·q²·Q: the 2D gauge anomaly coefficient computed from lattice zero modes. Bounds (numerical, not proved): the index stays qQ up to 90° a square and fails beyond (0 at 120° and 180°). Not covered: nonabelian backgrounds (the color and isospin anomalies), and gravity.

**Proved (Lean, `Index4D.lean`, `Index4DIndex.lean`): the overlap index in a 4D gauge field, exactly.** In 4D the smallest torus with the right index is 2 × 3 × 2 × 3 at 60° a square, one flux quantum in each of the planes (1, 2) and (3, 4): 144 dimensions. The 4D Wilson–Dirac operator at mass −1, with the Euclidean gammas in the chiral basis, is written once for any ring. H = γ⁵D_W is Hermitian for every link field: the backward hop, shifted along the torus, is the conjugate of the forward hop site by site, because γ⁵(γ^μ − 1) and γ⁵(−γ^μ − 1) are each other's adjoints. A triangular certificate fixes the signature: if each vⱼ uses only the first j basis vectors and H vⱼ vanishes on the ones before j, the vⱼ are pairwise orthogonal, term by term one way and by Hermiticity the other. Each row of H has 17 entries, so a certificate stores the rows, sorted as gaps between columns and checked once to be those of H, and each vector up to its entry j; the kernel checks each vector by row sums, one theorem per vector, since in a single check the cost grows far faster than the number of vectors. A field of charge 1 has signature (73, 71), index 1 = Q₁₂·Q₃₄; charge −1 also has index +1, so the index goes as q²·Q₁₂Q₃₄, the shape of the 4D abelian anomaly; with the flux in the plane (3, 4) reversed it is −1; with flux in the plane (3, 4) only it is 0, so the index needs flux in both planes. The plaquettes are checked. Each certificate, found outside Lean by exact elimination over ℤ[ζ₁₂], about 9 000 entries of up to 490 bits, is checked in a few minutes and about 7 GB of memory. Not covered: the same single flux in the plane (1, 2), which meets a vector of norm zero in this elimination order, charge 2 (120° a square, beyond the bound) and −3 (finer phases than Z12), nonabelian backgrounds and gravity.

**Proved (Lean, `Conservation.lean`): conservation of energy and momentum.** Three exact forms. *In every frame:* a 4-momentum is an event H(p), additive in p and determining it, and a frame change A·H·A† is additive, so if the incoming 4-momenta sum to the outgoing ones in one frame they do in every frame, and the invariant mass s = det H(Σp) of the total changes only by the scale |det A|². A decay in integers: a particle of mass 10 at rest, (10, 0, 0, 0), splits into two of mass 3, (5, 0, 0, ±4); the boost 2 + j gives, from the balance at rest alone, (50, 0, 0, 40) = (41, 0, 0, 40) + (9, 0, 0, 0), one product now at rest, with masses 30, 9, 9, three times the old ones. *On the lattice (discrete Noether):* on the torus of `Index4D.lean`, over any commutative ring with a conjugation, H = γ⁵D_W commutes with translation by e_ν whenever the links are invariant along e_ν, constant links and the free field among them; so H keeps every eigenspace of the translation, the lattice momentum, and translation keeps every eigenspace of H. The alternating wave (−1)^(x₁)·u of `Doublers.lean`, on a torus of even length in direction 1, has momentum π along e₁ and 0 along the others, and so does H applied to it. *The current, in momentum space:* γ⁰p̸ is self-adjoint for φ†ψ, so for two solutions of one mass, p̸′φ = mφ and p̸ψ = mψ, the transition current is orthogonal to p − p′, φ̄(p − p′)̸ψ = 0: the divergence of the cross term of the current of φe^{−ip′x} + ψe^{−ipx} vanishes, ∂·J = 0 on solutions of the free Dirac equation. Not covered: a time evolution and the energy it conserves, the lattice momentum in a gauge field that is not translation invariant (where only a gauge-covariant translation can commute with H), and the continuity equation on the lattice.

## Gaussian, Eisenstein and tessarine integers

The integer rings supply the engine's discrete symmetries (finite unit groups), while the continuous motions come from exponentials of units. All rings below share one pair representation and one sum; only the product changes.

### One product family

Read a pair as T(p, q) = q + p·g, where g is the generator, the pair (1, 0), with g² = a + b·g. The product is T(p, q)·T(r, s) = T(ps + rq + b·pr, qs + a·pr). The discriminant b² + 4a sorts the rings into the same classes as the motions:

| Ring | g² | Discriminant | Type | Unit group |
| --- | --- | --- | --- | --- |
| Gaussian ℤ\[i\] | −1 | −4 | elliptic | Z4 |
| Eisenstein ℤ\[ζ₃\] | −1 − g | −3 | elliptic | Z6, generated by 1 + ζ₃ = T(1, 1) |
| Dual numbers | 0 | 0 | parabolic | infinite (1 + nε) |
| Split-complex | +1 | +4 | hyperbolic | ±1, ±j |
| Golden ℤ\[φ\] | 1 + g | +5 | hyperbolic | ±φ^n |

No real choice of (a, b) gives a loxodromic ring; that class needs complex coefficients, matching Section 3.

A distinction to keep straight for ℤ\[φ\]: the ring is hyperbolic-type (two real embeddings, discriminant 5), but its fundamental unit φ has norm −1. Multiplication by φ in the basis {1, φ} is the Fibonacci matrix, so the map is loxodromic (t = −1) even though the ring is not.

### Gaussian integers

- Square lattice; the units 1, i, −1, −i act on pairs as quarter-turns.
- The partner map is multiplication by −i, so the four signed endpoints (±0, ±∞) form one orbit of the Gaussian units.
- From prior work: with these four as seeds, the mediant (Stern–Brocot) construction reaches every rational direction around the circle exactly once. Multiplying by z scales the neighbor determinant by N(z), so only the Gaussian units preserve neighbor structure.

### Eisenstein integers

- Triangular lattice; the units form Z6 = Z3 × Z2. (1 + ζ₃)³ = −1, so the Z2 factor is −1.
- Triality is reduction mod (1 − ζ₃), whose norm is 3: T(p, q) ↦ (p + q) mod 3.
- This is the ring behind the charge side of Section 8.

### Tessarines

- Commuting i (i² = −1) and j (j² = +1); isomorphic to ℂ ⊕ ℂ via e₊ and e₋ (Section 4). k = ij is a second elliptic unit.
- The integer tessarines ℤ\[i, j\] contain the Gaussian integers but not the Eisenstein ones, since ζ₃ = (−1 + i√3)/2 needs √3.
- A ring containing both i and ζ₃ is ℤ\[ζ₁₂\] (ζ₁₂³ = i, ζ₁₂⁴ = ζ₃). It is a commutative field of degree 4, dense in the plane, and different from the tessarines: it has no hyperbolic unit.
- Open: whether the engine should carry the Eisenstein structure inside the tessarine layer (by adjoining √3), alongside it (as a separate charge label), or through ℤ\[ζ₁₂\].

## Prior art and differences

Most individual pieces are established; the engine's distinct content is the assembly and a few specific choices: no quotient anywhere, the p/q = tan convention, a free ω, a commutative unit algebra with a loxodromic unit, and ε as the differential layer for every unit.

| Prior art | What the engine shares | Where the engine differs |
| --- | --- | --- |
| Projective geometry, homogeneous coordinates | pairs up to scale; points at infinity | never quotients; arithmetic runs on representatives; signed endpoints ±0, ±∞ |
| Cayley / Weierstrass half-angle substitution | rational coordinates on the circle; rotations as Möbius maps | p/q = tan θ, not tan(θ/2); the lost bit is kept in the pair's sign |
| Stern–Brocot tree, Farey sequences | the mediant; unimodular neighbors | four seeds around the full circle instead of one quadrant |
| Wheels (Carlström) | total division keeping ∞ | 0/0 is the ratio of its zeros' coefficients, (a·0)/(b·0) = a/b, instead of absorbing; ω = 1/ε is free |
| Meadows (Bergstra and Tucker) | total division | a/0 = aω instead of 0, and a multiplicative zero acts as ε, so multiplication stays reversible |
| Möbius classification | elliptic, parabolic, hyperbolic, loxodromic | one invariant t = trace²/det; loxodromic reached with real matrices via det < 0 |
| Split-quaternions (coquaternions) | real 2×2 matrices, norm = det | classification read from vector type plus norm sign; null cone handled unquotiented |
| Tessarines (bicomplex numbers) | commuting i, j with j² = +1 | adds m with m² = k (a mirror pair of spirals on pairs, a quarter-turn on points) and a commuting ε |
| Dual numbers, automatic differentiation, smooth infinitesimal analysis | ε² = 0 carries the first derivative | ε spans every unit, giving a Lie algebra layer used for step control |
| Projective geometric algebra; dual quaternions (Gunn, De Keninck) | homogeneous coordinates plus a null basis vector; rigid motions as exponentials; physics simulation | PGA is a Clifford algebra with anticommuting generators covering Euclidean motion; the engine is commutative and includes boosts and loxodromic spirals |
| Symplectic integrators; Sundman and Poincaré time transformations | area-preserving steps; adaptive time via fictitious time | apply only when the algebra is used as a conventional integrator; the engine itself is a primitive discrete process |
| KAM theory; standard map (Chirikov, Greene, MacKay) | breakup thresholds, golden torus | used as the engine's step-size test case |
| Toroidal coordinates; Thurston's 3D geometries | nested tori; flat, Nil, Sol by trace | read as one geometry per motion class |
| Riemann–Silberstein vector; 2-spinors and the celestial sphere (Penrose) | E + iB; spinors as homogeneous coordinates | the field's class read off the same m² = z table |
| Spin-Z4 and spin-c structures of the Standard Model | a discrete link between (−1)^F and internal charges | target for hypothesis H1, derived from the Eisenstein Z6 if possible |
| Arnold's Euler geodesics; vortex methods; SPH | fluids as volume-preserving flow; particle methods | det kept unquotiented as density; same algebra for both regimes |

### Quotient ledger

Each row is a quotient that standard treatments assume silently and the engine removes, with what removing it bought and cost. New rows are added as further assumed quotients are found.

| Assumed quotient | Replaced by | What it bought | What it cost |
| --- | --- | --- | --- |
| ω as the single projective point | free ω = 1/ε | associativity; determinate products | none found |
| 0/0 → 0/1 normalization | zeros held as ε, so 0/0 is a ratio of coefficients | commutes with Möbius maps; no special case | multiplication cannot tell 0 from ε |
| ε² = 0 | free ε | commutators at second order; order tracking | infinite series, truncated by choice |
| x·0 = 0 | multiplicative zero acts as ε | reversible multiplication | distributivity at exact cancellations |
| 0/0 absorbing | (a·0)/(b·0) = a/b, from the one ε | direction-of-approach data, with no further variable | none found; a free ⊥ = ε₁/ε₂ was considered and dropped, since nothing produces a second, independent ε |
| commutativity | composition order kept | phase residuals, the candidate for time | bracketing discipline |
| the reals as completed digit strings | values as closures of operations | the algebraic / transcendental split as finite versus counter-driven processes | transcendental values never finish |
| angles as state | pairs (tangents) as state | exact rotations; no branch cuts or poles | angles only as readouts |
| motion class read on points | class on pairs kept beside class on points | the stretch of an m-type motion, which points do not see | two classifications to keep apart |
| background continuous time | primitive steps | time as an output | no retiming; step size is physics |

## Open questions and test plan

The first milestone is hypothesis H1, tested in three Lean steps; the rest of the plan formalizes the algebra and then prototypes the engine. Every test states its target without building the answer into the definitions.

### Pre-Lean checks

These checks are cheap and could invalidate the theory before any formal work. The first two were run on the Standard Model field table, and are now also proved by decide in `SpinSign.lean`:

| Field | Fermion parity | Isospin sign | (−1)^(3(B − L)) | Color triality | 3(B − L) mod 3 |
| --- | --- | --- | --- | --- | --- |
| q\_L | −1 | −1 | −1 | 1 | 1 |
| u\_R, d\_R | −1 | +1 | −1 | 1 | 1 |
| l\_L | −1 | −1 | −1 | 0 | 0 |
| e\_R, ν\_R | −1 | +1 | −1 | 0 | 0 |
| Higgs | +1 | −1 | +1 | 0 | 0 |
| gluon, W, B | +1 | +1 | +1 | 0 | 0 |

1. **Isospin Z2 as the spin sign: fails.** Right-handed fermions and the Higgs break the match. The Z2 of the Z6 cannot be the SU(2) center if it is also the spinor sign.
2. **Z6 through 3(B − L): passes.** 3(B − L) mod 3 equals triality and 3(B − L) mod 2 equals fermion parity on every field, including ν\_R. This is H1′ (Section 8), and it reproduces the B − L requirement of the published Spin-Z4 and spin-c constructions.
3. **Placement of color: constraint.** If the Eisenstein generator used the same unit as spatial rotation, color would be a 240° spinor rotation, which is false (rotating a proton does not change quark colors). Two ways out: separate product channels on the same pairs (⊗ for space, eis for color), or ζ₃ in the k-circle of the tessarines. In the tessarines, e^(iα)·e^(kβ) form (U(1) × U(1))/Z2: the two circles share only −1, the same gluing as a spin-c structure.
4. **Sphere versus torus: resolved for space.** The Lorentz layer needs complex pairs with one shared scale (the celestial sphere). The tower of Section 4 has separate scales (a torus). Space uses the sphere: a tessarine read as the spinor (z₊, z₋) has one shared complex scale, and its ratio is a point of the celestial sphere (`Spinor.lean`, `Spacetime.lean`). Towers with separate scales remain a different construction, not used for space.
5. **Anomalies: open.** A B − L-based symmetry is consistent only with three right-handed neutrinos or a replacement sector. H1′ fails if the theory forbids ν\_R. Check against the discrete-anomaly literature before formalizing.
6. **Engine warm-up: to run.** A short script stepping the pendulum symplectically should see the ε-based Lyapunov estimate flag breakup near K ≈ 0.9716.

### Tests for H1 (Lean)

- [x] **Step 1.** Define the rotation action on unquotiented pairs. Prove a full physical rotation acts as −1 on pairs and as the identity on projective points. Both laws act on the same pairs: prove 2π gives +1 under the vector law and −1 under the spinor law. *Done, `FullTurn.lean`:* spinor law x ↦ r ⊗ x, vector law v ↦ (r ⊗ r) ⊗ v. Two half-turns give −x and v; four quarter-turns give −4·x and 16·v (same sign, the scale is the residual); any r whose rotation is the identity acts by r.q and r.q², so the vector law's scale is always positive.
- [x] **Step 2.** Fix an embedding of the Eisenstein layer into the engine (see the tessarines open question). Prove T(1, 1)³ is the same map on pairs as the −1 of step 1, not merely the same symbol. *Done for the separate-channels embedding, `FullTurn.lean`.* Automatic: −1 acts as −x in every product channel. The tessarine and ℤ\[ζ₁₂\] embeddings are not treated.
- [x] **Step 3.** Encode H1′ and check every Standard Model field by decide, as in Center.lean: 3(B − L) mod 3 equals triality and 3(B − L) mod 2 equals fermion parity. *Done, `SpinSign.lean`,* with ν\_R and the gauge bosons. Also on the pairs: the field's unit 1^(3(B − L)) squares to ω^t and cubes to −1 exactly for fermions. The isospin reading fails on u\_R, d\_R, e\_R, ν\_R and the Higgs.

### Formalizing the algebra (Lean)

- [x] The invariant t = trace²/det is well defined on the projective quotient, and the four classes partition invertible matrices, including loxodromic via det < 0. *Done, `MotionClass.lean`,* over Gaussian integers, with the null cone and the 0/0 hole kept apart.
- [ ] The tessarine algebra with m² = k: exactly four square roots, and the e₊/e₋ split sends k to (i, −i). *Partly done, `MotionClass.lean`:* the e₊/e₋ components are the eigenvalues of every tessarine on complex pairs, and every square root of k is a quarter-turn on points. "Exactly four" is not yet proved.
- [x] The ε layer: f(x + ε) = f(x) + f′(x)·ε for polynomial f, and (a + bε)² = k forces b = 0. *Done, `Derivative.lean`:* the first with ε free, up to a remainder ε²·(a polynomial in ε), every higher coefficient being Taylor's; the second under ε² = 0, wherever neither 2 nor k divides zero, with k + cε having the root m + (c/2m)·ε. Also the chain rule along an orbit: the ε part of a state after n steps is the product of the steps' Jacobians. A held exact zero does not give the derivative: it always moves at rate +1, so the shift x + ε has to be written.
- [x] Free-variable arithmetic (ε, ω = 1/ε) is associative, multiplication on values aεᵏ is a group, and with the two guards no operation constructs (0, 0). *Done, `Zero.lean`:* values are rational functions in ε, so the arithmetic is a field's. Multiplication holds an exact zero as ε, is associative and commutative, and gives every value an inverse, the exact zero included (its inverse is ω). Nothing is divided by 0. Orders add under multiplication, and the lowest order wins in a sum.
- [ ] Define exact zero, residual and endpoint as separate types with an explicit exact-zero → ε conversion, and prove distributivity under the hypothesis that b + c is not an exact zero. *Partly done, `Zero.lean`:* the conversion is the map `held` (0 ↦ ε) that multiplication and division apply, not yet separate types. Distributivity holds when none of b, c, b + c is an exact zero, and fails under the stated hypothesis alone. Endpoints (the shadow to ±0, ±∞) are not yet modelled.
- [ ] Tessarine as spinor: via the j-split, prove e^(θk) multiplies the ratio z₊/z₋ by e^(2iθ), e^(θj) multiplies it by e^(2θ), and e^(θi) leaves it unchanged. *Done for single elements, `Spinor.lean`:* x scales the ratio by x₊/x₋, and the class on points is the class of that multiplier for every tessarine; a + c·k scales it by (a + ci)² up to a positive scale, a + c·j by a real, i by 1. The flows themselves are not exact over the integers and are not formalized.
- [x] Two axes: the round trip of two tessarines is a scalar, and round trips across a second axis through ±1 leave a residual: a rotation for two rotations, a rotation for two boosts (Thomas–Wigner), a boost for a rotation and a boost. *Done, `TwoAxes.lean`,* for one pair of axes and specific elements.
- [x] Spacetime: events as Hermitian matrices with det = T² − X² − Y² − Z², maps multiplying it by |det A|², spinors squaring to light rays that transform as events, the 2D squaring map as the real slice, and ψψ† written with tessarine conjugations. *Done, `Spacetime.lean`.*
- [x] Spinors over ε: the shared order is scale and the difference of orders is the direction's order (near 0 or ∞); the light ray's orders; shadows of leading-term spinors, unmoved by scaling and commuting with finite tessarines; the boost with Doppler factor ω as the headlight effect. *Done, `Orders.lean`,* on the real slice for general values and by leading terms for complex components.
- [x] Dirac version: with tessarine components and entries a + c·k, one matrix acts as A on one half and A* on the other; the halves are left- and right-handed Weyl spinors, j is γ⁵, i the vector and k the axial phase, conjJ is parity, the currents are light rays related by the mirror on events, and the mass pairing scales by det A. *Done, `Dirac.lean`.*
- [x] Clifford relation: gammas built from conjJ, matrices with entries a + c·k, and j satisfy γ^μγ^ν + γ^νγ^μ = 2η^μν; i·γ⁰γ¹γ²γ³ = −j; p̸p̸ = p·p; the Dirac equation forces the mass shell; (1, −j) is a rest solution. *Done, `Clifford.lean`;* Lorentz covariance of the gammas and the Dirac equation in every frame *done, `Covariance.lean`.* The Dirac current as a 4-vector *done, `Current.lean`.*
- [x] Lattice gauge coupling: a lattice Dirac operator with Gaussian link phases (Z4) is exactly gauge invariant, with and without mass; plaquettes are gauge invariant; a uniform field with plaquette i is not pure gauge. *Done, `Gauge.lean`,* for Z4, and for Z12 in `Lattice12.lean`; the axial charge in `Axial12.lean`; the doublers and the Wilson term in `Doublers.lean`; the Ginsparg–Wilson relation and the free overlap in `GinspargWilson.lean`.

### Engine prototypes

- [ ] A pendulum stepped symplectically. The ε-derived Lyapunov detector should flag golden-torus breakup near K ≈ 0.9716.
- [ ] Exact-arithmetic stepping stays tractable over long runs: measure how fast denominators and ε-orders grow.
- [ ] 2D point vortices conserve their invariants (energy, impulse, angular impulse) under the stepper.
- [ ] An SPH prototype computes density as density at start / det from the unquotiented layer.

### Open design questions

- **Transformation laws.** Pairs carry no fixed reading; each quantity declares a vector or spinor law. Open: how the law attaches to a quantity, as an explicit type tag or derived from its charge.
- **Commuting or anticommuting i and j.** Commuting gives tessarines (k² = −1); anticommuting gives split-quaternions (k² = +1). Commuting puts the whole unit algebra on one axis (±1) on points, so it has no commutator residual; the time mechanism of Section 7 needs state outside it.
- **Where the Eisenstein structure lives.** Inside the tessarine layer (adjoining √3), alongside it as a separate charge label, or through ℤ\[ζ₁₂\].
- **How ε mixes** if any of the other units do not commute.
- **Order of cancelled residuals.** How should a cancellation between residuals (εa − εa) record its order, if at all?
- **Field dynamics.** What structure supplies Maxwell's equations: a field over a spacetime lattice, and in what discretization?
- **Source of B − L.** H1′ needs an integer label 3(B − L) on every field. Where does it come from in the pairs? *Answered from stated inputs, `Anomaly.lean` and `VectorLike.lean`:* anomaly cancellation on one generation with ν_R leaves the lattice of 6Y and T = (3(B − L) − 6Y)/3; a tessarine phase is a symmetry of massive fermions exactly when it is Gaussian, the same on both halves; on the lattice that leaves the multiples of 3(B − L), the 3 being the number of colors. Inputs: the matter content, anomaly cancellation, and that the charge is exact on massive fermions.
- **Orders and turns.** A quarter turn (×i) changes direction and leaves the order alone, so a lap returns to the same order. A helix, where a quarter turn also carries a quarter order (a generator i·0^(1/4), whose fourth power is ε), is the alternative; it is not pursued.
- **Dimension.** A 2D engine could at most reach Newtonian gravity, through an emergent clock rate (hypothesis), and not full general relativity. Which layer adds the further dimensions?
- **Spacetime in tessarine terms.** How is the null vector ψψ† written with tessarine operations, and which of the tessarine conjugations (flipping i and k, flipping j, or both) plays the role of †? *Answered, `Spacetime.lean`:* for a tessarine x read as the spinor (x₊, x₋), the diagonal of ψψ† is x · conjI(x) and the off-diagonal is x · conjIJ(x), where conjI flips i and k (conjugating both components) and conjIJ flips i and j (conjugating and swapping them). So † on a spinor is conjI, and the light ray also needs conjIJ, because tessarine multiplication alone never mixes the two components.
- **Complex structure of the mixing matrices.** Should the 2×2 matrices that mix z₊ and z₋ have entries built from i or from k, given that i is the hidden phase and k the rotation unit? Answered by the Lean work: for a 2-spinor (z₊, z₋) they are ordinary complex matrices with entries built from i (`TwoAxes.lean` uses [1 i; i 1]); entries a + c·k are the choice when each component is itself a tessarine, where one matrix gives A on one half and A* on the other (`Dirac.lean`).
- **Dirac version.** Does the 8-real construction (full tessarine components, transformations built from 1 and k) reproduce left- and right-handed Weyl spinors with j as chirality? *Answered, `Dirac.lean`:* yes. The left half is a left-handed Weyl spinor, the right half turned by E a right-handed one, j acts as γ⁵, conjJ is parity, and the halves pair into a mass term invariant for det A = 1.
- **Gauge coupling.** Which link group: Z4 (Gaussian units), Z6 (Eisenstein units, carrying triality and fermion parity), or a continuous phase? And can 3(B − L) be read as a power of the vector phase i rather than assigned as data? *Partly answered, `Gauge.lean`:* Z4 works, exactly gauge invariant with physical fields; Z12 (`Lattice12.lean`) holds Z4 and Z6 together, with every charge coupling through its power of one link field, and 3(B − L) is the vector phase's exponent: ζ^(3(B − L)) cubes to i^(3(B − L)).

## Notation and glossary

ω always means the free infinity 1/ε. Its shadow, the pair (1, 0), is written ∞ as an endpoint and g as a ring generator (i under ⊗, ζ₃ under eis). Likewise (0, 1) is 0 as an endpoint and 1 as a ring element.

| Symbol or term | Meaning |
| --- | --- |
| (p, q) | an unquotiented pair; value p/q, vector q + ip |
| ±0, ±∞ | signed endpoints (0, ±1) and (±1, 0) |
| ω | 1/ε, the free infinity; its shadow is the endpoint ∞ |
| ζ₃ | (−1 + i√3)/2, with ζ₃² + ζ₃ + 1 = 0 |
| T(p, q) | q + p·g in a quadratic ring with g² = a + b·g |
| g | ring generator: the pair (1, 0) read as a ring element; i under ⊗, ζ₃ under eis |
| t | trace²/det, the projective class invariant |
| i, j, k, m, ε | units with i² = −1, j² = +1, k = ij, m² = k; ε a free infinitesimal |
| e₊, e₋ | idempotents (1 ± j)/2 splitting the tessarines into two copies of ℂ |
| φ, ψ | (1 ± √5)/2; ψ = 1 − φ = −1/φ |
| F(n), L(n) | Fibonacci and Lucas numbers |
| s | recurrence coefficient in a(n+1) = s·a(n) + a(n−1); circle center s/2 |
| M(z) | mediant map (z − 1)/(z + 1), a quarter-turn about i and −i |
| τ, σ, ϕ | toroidal coordinates: torus label, tube angle, hole angle |
| A | cat map \[2 1; 1 1\] |
| K | standard-map coupling, (time step)² × g/L for a pendulum |
| Elliptic | rotation-type; 0 ≤ t < 4 |
| Parabolic | shear-type; t = 4 |
| Hyperbolic | stretch-type; t > 4 |
| Loxodromic | spiral (stretch and turn); t < 0 or not real |
| Null cone | det = 0; singular elements, t = ∞ or undefined |
| Unquotiented | kept as a pair, not reduced to a ratio (homogeneous coordinates) |
| Symplectic | preserving phase-space area or volume |
| Discretization artifacts | errors from finite steps: energy drift, spurious chaos, step resonance |
