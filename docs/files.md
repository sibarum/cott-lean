# Files

Part of the [cott-lean documentation](../README.md#documentation).

Every module of the `CottLean` library and what it contains. The experiments list their own files in their
READMEs.

| file | contents |
|---|---|
| `CottLean/T/Basic.lean` | the pair, the nine values, the operations |
| `CottLean/T/Gaussian.lean` | `⊕` and `⊗` are ℤ\[i] |
| `CottLean/T/Fraction.lean` | `+` and `*`; distributivity exactly; the same-ratio relation |
| `CottLean/T/Recovery.lean` | when an operand can be read back |
| `CottLean/T/Powers.lean` | the integer exponent laws; the norm `p² + q²`, and `z(T) = T ⊗ T` with norm `N²` |
| `CottLean/T/MediantTree.lean` | the mediant from the four seeds |
| `CottLean/T/Wheel.lean` | fraction arithmetic is a wheel; `0ω` across both |
| `CottLean/T/TangentAddition.lean` | `⊗` against the wheel's tangent addition |
| `CottLean/T/Quotient.lean` | the quotient by a multiplicative set; it is a wheel, and `⊕` does not survive it |
| `CottLean/T/CommonMeadow.lean` | T against the rational common meadow |
| `CottLean/T/Fracpair.lean` | Bergstra and Ponse's fracpairs, read in T |
| `CottLean/T/Residue.lean` | each law's discrepancy is one added residue `T(0,k)` |
| `CottLean/T/Dual.lean` | `⊕` with `+` is ℤ\[ε]; `⊕` with `*` is ℤ × ℤ |
| `CottLean/T/Exponential.lean` | an exponential in each coordinate carries `⊕` to `*` on the quadrant `0 ≤ p, 0 ≤ q`; the `ℓ`-adic valuation carries it back; two exponentials share a ratio exactly when the exponents share a difference |
| `CottLean/T/Quadratic.lean` | one product for every quadratic ring; split-complex; ℤ[j] is not ℤ × ℤ |
| `CottLean/T/Velocity.lean` | `⊚` against the wheel's velocity addition; the light cone |
| `CottLean/T/Parallel.lean` | the parallel sum `∥`; ℤ[ε] through the reciprocal |
| `CottLean/T/Norm.lean` | one norm decides recovery and inverses for every product; the two projections |
| `CottLean/T/CottType.lean` | draft: a COTT type, two commutative operations, each with a unit and an undo that returns the unit up to an integer residue, reversible exactly where that residue is non-zero; `C` (`re + im·i`), `SD` (`re + hy·j`) and `Q` (`num ÷ den`) as instances, each its own carrier with its own operations and named elements, encoded in `T` only through `toT`; the parallel sum is `Q`'s add through the reciprocal (`Q.parSum`), not a type |
| `CottLean/IR/Syntax.lean` | the top of the lowering pipeline: an expression as written (integers, `i`, `j`, `+`, `·`, `÷`), every construction kept, nothing able to fail; `Err`, why a lowering refused; `lift2`, one node of a lowering, accepted exactly when both children are |
| `CottLean/IR/Dialect.lean` | lowering into `C` (`i² = −1`), `SD` (`j² = 1`) and `Q` (`÷` kept as `num ÷ den`, `1 ÷ 0` lowering to `ω`); each respects the operations by construction and refuses exactly what it lacks (`ok_toC_iff`, `ok_toSD_iff`, `ok_toQ_iff`) |
| `CottLean/IR/Reduce.lean` | the ratio quotient with its residue: a `Q` pair as its ray and its size `gcd(num, den)`; the size puts the pair back (`lift_reduce`), the ray is coprime off `0 ÷ 0`, and only positive scale is divided out (`reduce_scale`) |
| `CottLean/IR/Field.lean` | the field `ℚ`, the only level where a zero denominator refuses; it agrees with `Q`'s `add` and `mul` (`toRat_add`, `toRat_mul`), reduction never changes its answer (`toRat_reduce`), and `solve` refuses exactly on `i`, `j` or a zero denominator in the whole expression's deferred pair (`ok_solve_iff`): `1 ÷ (1 ÷ 0)` solves to `0` |
| `CottLean/IR/Term.lean` | the atom IR, the most permissive level: integers, `ω`, variables, user functions, `add`, `mul`, `div`, a power `x^e` and a logarithm `log_x y`. There are no imaginary units: `i`, `j` and `k` are the unevaluated powers `(−1)^(1/2)`, `1^(1/2)` and `0^(1/2)`, and any base with any exponent is a generator. `eval` reads a term through an `Interp` (variables, functions, a division that may have no value, a power, a logarithm), `none` where it has no value. `Consolidation` spells out the quotient consolidation applies (associativity, `+` commuting, integers commuting with everything and acting as scalars; not `·` commuting, not distributivity), which every ring satisfies; `Interp.Fractions` and `Interp.Powers` are the laws of the later passes (same base `x^p·x^q = x^(p+q)`, integer powers, `x^(log_x y) = y`; not `(x^p)^q = x^(pq)`, not `x^p·y^p = (xy)^p`) |
| `CottLean/IR/Rewrite.lean` | rules, single steps and their log, for any rule set: `steps` lists every step available anywhere (innermost first), `run` takes one at a time until none applies, `replay` audits a log without trusting `run`; a step keeps the value and shrinks the weight wherever its rule does at the root (`eval_step`, `weight_step`), so `run` stops in a normal form (`run_normal`), and the auditor accepts its log (`replay_run`) |
| `CottLean/IR/Consolidate.lean` | combines: when two operands of one `+` or `·` join, from which come the rules that find them at the root, across associativity, and (for `+` only) across commuting; proved once for every combine (`Combine.rules_sound`, `Combine.rules_shrink`). The consolidation pass: integer arithmetic and like terms `m·g + n·g ↦ (m + n)·g`, sound in every algebra with the consolidation laws (`consolidation_sound`, `eval_consolidate`), and `one-mul`, `1·x ↦ x` and `x·1 ↦ x`; `x·y + y·x` stays apart |
| `CottLean/IR/Powers.lean` | the fraction pass (exponent arithmetic in lowest terms, `k·(x/k) ↦ x`) and the power pass (`same-base`, `int-pow`, `pow-log`), each sound under its own laws (`fractions_sound`, `powers_sound`), and `simplify`, which runs all three (`eval_simplify`). Derived, not decreed: `i² = −1`, `j² = 1` with `j` never evaluated, `k² = 0^1` kept, `(0^(1/3))³ = 0^1`, `1^(log_1(−1)) = −1`, and `1^(b/2)` squares to `−1` without being `i` |
| `CottLean/IR/Model.lean` | the turn model: a reading in `ℂ` where `x^e = exp(e·L x)` and `L 1 = 2πi`, so `1` is the full turn; it satisfies every fraction and power law (`turn_fractions`, `turn_powers`), so they are not empty. In it `i` is `I` (`turn_i`), `j = 1^(1/2)` is `−1` (`turn_j`; the principal reading would give `1`), and `log_1(−1) = 1/2` (`turn_b`) |
| `CottLean/IR/Explore.lean` | designing an algebra from named generators: `words` multiplies them in every order up to a length and `elements` lists the distinct simplified products with `1`; since every power of every base is already a term, the basis is counted by base, not by product: `bases` gives each product's skeleton (the bases it meets in order, exponents written `q`, integer coefficients dropped), `basesComm` the same if products commuted (at most `2^m` for `m` bases), `growth` the three counts by length; `named` writes results back in the generators as whole powers, with the fewest factors, so with `k = 0^(1/2)`, `2·k·k` reads `2·k^2` |
| `CottLean/IR/Playground.lean` | not part of the library: a place to try designs, run with `lake env lean CottLean/IR/Playground.lean`; prints tables in the generators' names, elements, bases, growth and step logs |
| `CottLean/T/Projection.lean` | the idempotents of every product; `*` alone has projections |
| `CottLean/T/Loss.lean` | what each product loses at a zero divisor, and the one integer that restores it |
| `CottLean/T/Angle.lean` | θ, `tan θ = p/q`, the table's angles, what each operation does to the angle; the angle is the ray; the mediant lies between |
| `CottLean/T/AnglePower.lean` | `tan(r·θ)` at any real exponent; the power at the integers; `arctan`'s half turn off them; `1^(1/2)` is no pair |
| `CottLean/T/Spin.lean` | the square of a pair as an exact rational rotation; composition; the double cover; every rotation of `SO(2, ℚ)` |
| `CottLean/T/Winding.lean` | the turn; comparing it with a rational by counting crossings; the count by squaring |
| `CottLean/T/Dial.lean` | the mediant descent toward a turn: neighbours, a certified bracket, its exact width, and its closing |
| `CottLean/T/RationalTrig.lean` | cosine and sine of a rational turn as rationals: exactly on the circle, with a proved error |
| `CottLean/T/PowerSum.lean` | `zⁿ = xⁿ + yⁿ` exactly; only `n = ±1` stay for every pair; `pⁿ = 2qⁿ`; Fermat at 3 and 4 |
| `CottLean/T/Atlas.lean` | the law atlas: every law, every pairing of an addition and a multiplication, graded and proved strongest |
| `CottLean/T/NoDivision.lean` | no equality lets `⊕` and division coexist, for any of the five products |
| `CottLean/T/Transform.lean` | Möbius transformations as matrices; every product as a family of them; discriminants, fixed points, sandwiches |
| `CottLean/T/CliffordPairs.lean` | which flat pairs are Clifford algebras: `⊗`, `⊚` and fraction `+` with `⊕` are the three on one generator, `*` is none over ℤ, every quadratic ring is an even part, and `Q`'s two undos generate Cl(2,0) |
| `CottLean/T/Registers.lean` | a traction in `w`-bit registers: the wrap keeps every operation, `⊕` included; a quotient of differences |
| `CottLean/T/Readings.lean` | the integers in the ratio and complex readings; the maps between them; no isomorphism |
| `CottLean/T/Unquotiented.lean` | the readings of a real pair that need no π (complex, difference, sum, ratio, product), how they relate, and each one's embedding of a number |
| `CottLean/T/LogPair.lean` | the logarithm as a pair: a scale in any base and a turn; `⊗` adds both; the turn keeps the ray and is decided by the winding count |
| `CottLean/T/Radians.lean` | the bridge to radians: `1^t`, the point from the scale and the turn, `log` in base `e`, the angle, and every relation stated with π |
| `CottLean/T/Bases.lean` | a base held by its scale and turn units; `log_b` for every base, `1`, `−1`, `i`, `0` and `ω` included; the named values as bases; James's rules for `0^(p/q)`, a reading of the value in `ZeroScale`, and which exponent laws hold in it |
| `CottLean/T/BasePowers.lean` | `b^x` from a base's units, through `1^t`; `b^(x + y) = b^x · b^y` |
| `CottLean/T/PairAlgebras.lean` | each reading as the homomorphism of an algebra on the pairs; no flat addition for `P`; converting between `C` and `(S, D)`, and carrying a product across |
| `CottLean/T/Coherence.lean` | coherence and interference of the embeddings: each embedding's phase under the linear readings, the line each pair of readings fixes, cancellation on the light lines, and the diagonal where the additive and multiplicative pictures meet |
| `CottLean/T/Interference.lean` | interference between the additive and multiplicative embeddings: each multiplicative embedding as an additive one displaced by a bias, translation and scaling, the crossed sums and the measure `m − log(1 + m)`, and the sign of an additive embedding as half a turn of `L` |
| `CottLean/T/Channels.lean` | the hidden channels of `Q` (a coefficient) and `D` (an offset along the diagonal): the coefficient acts on `D` as a coefficient, the offset acts on `Q` only through `t/k` and not as a function of `Q`; they do not commute; through `L` the coefficient is pure scale and the offset carries the turn to `1/8` |
| `CottLean/T/ZeroScale.lean` | `Z(p, q) = p·0^q`, a coefficient and an order of zero, the order an unquotiented pair: why `L`'s scale coordinate, the dual numbers, cannot hold it; `0·ω = 1`, and `−0 ≠ 0` with the sign in the coefficient; `0^(p, q) = Z(1, (p, q))`, its product law and the failure of the reciprocal law; the ratio and direction quotients; `0^Ω`, where orders with `b = 0` land, and multiplying by it is the coefficient quotient |
| `CottLean/T/ZeroAlgebra.lean` | `Z(p, q) = p·0^q`, `E(p, q) = q + log₀ p` and `B(p, q) = log_p q`: `Z`'s ring the Laurent polynomials and each traction product as `Z` with one relation on `0`; `E = log₀ Z`, turning `Z`'s product into `+`; `B` as `E ÷ E` at order `0`; the products of the pair `p + 0q` forced to `qtimes` |
| `CottLean/T/ZeroPoint.lean` | `Z((p, q), (a, b))`, the value `(q + i*p) * 0^(a/b)`: a point and an order of zero, a pair of pairs whose product never mixes the levels; scaling by zero keeps the point and loses nothing; the log reading turns the product into `+` at both levels, the order kept whole as the radial count beside the winding; the polar reading of the standard part keeps the direction and drops the magnitude, a quotient of the value; `L`'s scale `0 : 0` is where any two infinite scales land, so `0·ω·(−1)` and `0²·ω³·(−1)` read alike and keep different orders |
| `CottLean/T/ZeroOver.lean` | `Z(c, (a, b))` with the coefficient from any commutative monoid, the levels never mixing; `ZT` is `ZOver ℤ[i]`, and a ratio coefficient `z/w` (`Nested`'s `TC`) holds `½`; reading a literal `0` as `Z`'s zero `1·0¹`, `p/0 · 0/q = p/q` and `0/0 = 1`, so `0/2 · 3/0 = 3/2` where traction's `*` gives `0ω` |
| `CottLean/T/Remainder.lean` | `a % b = b·frac(tan(arg(b + i·a)))` as a reading of the unquotiented pair: homogeneous of degree `1`, so it sees the scale the ratio quotient forgets; the Euclidean walk to `(±gcd, 0)`; the ratio and the remainder together tell pairs apart except where `b ∣ a` |
| `CottLean/T/Split.lean` | a quotient with its residual kept: every pair but `0ω` is `((p₀, q₀), k)`, its mediant-tree node and its size `gcd(p, q)`, uniquely, with `k` a residue; the residuals stack, size then sign; `⊗` respects the ray and multiplies the sizes, `⊕` reads them; `%` carries the size and `⌊a/b⌋`, its own residual, ignores it, and Euclid's walk computes it; `log_b` adds `log_b k²` to the scale, keeps the turn, and with the carry written down takes `⊗` to `+` exactly; the carry decided in integers from the half-planes of `x`, `y` and `x ⊗ y`, with no π |
| `CottLean/T/Residual.lean` | the residual of an exact cancellation: `Z` with an unreduced ratio as coefficient, `x − x = 0·x` by distributing, its value independent of how `x` is written, `0/0` as the ratio of what cancelled, and `+` counting exact cancellations |
| `CottLean/T/ResidualProjection.lean` | the residual's laws: the standard part carries `+` and `·`, the laws hold off an exact cancellation and fail at one only inside `st`'s fibers, distributivity on values, and no associative projection keeping what cancelled |
| `CottLean/T/RootAlgebra.lean` | `X(p, q) = p·√q`: the exact product carries the sign of `√m·√n`, associates off a radicand `0` and cannot at one; `√1 = −1`, the turn of a positive number taken as the full turn; `ℤ[√n]` read through `√n`, giving `C`, `D` and the denominator for the rows `⊗`, `⊚`, `+`; `X = q^(½ + B(q, p))·1^½` |
| `CottLean/T/Drift.lean` | both readings side by side, with the conjugate for the complex inverse; the drift between them |
| `CottLean/T/Over.lean` | `T`'s formulas over any commutative ring; `x · (1/x) = T(pq, pq)`; when `+` and `·` can be undone in a domain |
| `CottLean/T/Ternary.lean` | Hall's planar ternary rings, `T(a, m, b)` read `y = a·m + b`; every field gives one |
| `CottLean/T/TernaryMeadow.lean` | the division form `a / m + b` in the involutive, common and neutral meadows, and which of Hall's axioms survive in each |
| `CottLean/Nested/Basic.lean` | `T2`, a pair of pairs: the embedding of `T`, the projection `flatten` as a Möbius transformation of the numerator, and `T2` against the common meadow |
| `CottLean/Nested/DivZero.lean` | `p/0 = tan(arg(p·i))`: sign-only on integers, the quarter turn on pairs, the numerator `flatten` loses at `0`, and parallel lines, with and without the `·i` |
| `CottLean/Nested/T3.lean` | `T3`, a pair of `T2`s: the embedding of `T2`, the projection's residue one level up, the two levels compounded into `T`, the leaves read by parity, and what a denominator erases |
| `CottLean/Nested/Ones.lean` | what erases against `1` at each depth, `a/ω + 1 = ω/ω`, and `0 ·` erasing one leaf at every depth |
| `CottLean/Nested/Epsilon.lean` | a zero that adds a layer: the Horner reading, `T` over `ℤ[ε]`, holding and releasing without loss, cancellation, and the standard part |
| `CottLean/Nested/NoRing.lean` | the laws that make `m · (n − n)` erase `m`, each isolated, and why the zero needs new room |
| `CottLean/Nested/Hotel.lean` | room for the zero: two groups on one carrier, `+` erasing and `·` never, distributivity after the standard part, and a Laurent-series model |
| `CottLean/Nested/Point.lean` | `T2` read as a point: ℚ(i), the exact inverse in integers, its residue, and where it splits from the reciprocal |
| `CottLean/Nested/QuadPoint.lean` | every quadratic ring over ratio coordinates: the inverse, its residue, and its collapse at the flat product's loss |
| `CottLean/Nested/RatioPoint.lean` | `T(C, C)`, a ratio of Gaussian integers: values, `rationalize` and `combine`, the round trips, the infinities |
| `CottLean/Nested/Compare.lean` | what each construction of ℚ(i) can undo, and exactly what each map identifies |
| `CottLean/Nested/Bicomplex.lean` | `C(C, C)`, the bicomplex integers: two units, the evaluations, zero divisors, `⊗` and `⊚` together, the complex norm |
| `CottLean/Nested/CliffordPairs.lean` | `C(C, C)` is a Clifford algebra over ℤ[i] and none over ℤ; twisted by the conjugation it is Cl(0,2) |
| `CottLean/Nested/BicomplexRatio.lean` | `C(T(C, C), T(C, C))`: the exact bicomplex inverse, its residue, the light lines, the other three corners inside it, the bicomplex units |
| `CottLean/Nested/Embeddings.lean` | how the corners fit together: the commuting cube, ℚ(i) twice in the top corner, the bicomplex numbers as `ℂ × ℂ`, and what cannot embed |
| `CottLean/Float/Basic.lean` | `TF`, `T` over a rounded carrier: each operation rounded once per coordinate, agreeing with `T` while every value stays in range, and a 3-bit rounding where the laws fail |
| `CottLean/Float/Residue.lean` | `Res`, a coordinate never stored as `0`: a coefficient and a grade, `c·ε^k`; grades add under `·`, and a zero and a pole cancel back to a plain coordinate |
| `CottLean/Float/Tropical.lean` | `+` on residues: the grade is the `min`, so grades form the tropical semiring, and an exact cancellation has no sum |
| `CottLean/Float/Tail.lean` | a coordinate as a formal sum of `c·ε^k`: `+` tropical on grades and lossless on terms, a cancellation raising the grade, and the product conserving the total |
| `CottLean/Float/Nested.lean` | `TR2`, a pair of float pairs whose coordinates are residues at every level; `flatten` adds grades, and `+` alone has no value, at the additive zero |
| `CottLean/Float/Erasure.lean` | the two erasures: `+` forgets the coefficient at `c + (−c)`, `·` forgets the grade at `ε^n · ε^(−n)` |
| `CottLean/Float/Grade.lean` | `TZ(p, q, z) = (p/q)·0^z`: a zero in `p` or `q` moves the grade, `0/0` is the grade cancelling, and the rewrite is not a homomorphism from the raw pair operations |
| `CottLean/Float/Neutral.lean` | one element neutral for both operations, read as `0` in a sum and `1` in a product; reversibility as uniform cancellation; Eckmann–Hilton. Kept for history only and due for deletion: not imported by `CottLean.lean`, so it is not built, axiom-checked or listed in `declarations.txt` |
| `scripts/LawAtlas.lean` | not part of the library: the grid search behind the atlas, checked against `T.Atlas.table` |
| `scripts/Declarations.lean` | not part of the library: writes `declarations.txt`, the name of every citable declaration in `CottLean`. cott-engine cites these names, and CI fails if the file is out of date. Experiments are not listed |
| `declarations.txt` | the generated list of every citable declaration in `CottLean`, sorted |
