# The rings on one carrier, and what they lose

Part of the [cott-lean documentation](../README.md#documentation).

One set of pairs, one addition `⊕`, and a product for every quadratic ring; each product as a family of
Möbius transformations; the classical formulas each product completes; and exactly what each product forgets.

## The rings on one carrier

**The mediant and `⊗` are the Gaussian integers** (`T/Gaussian.lean`). `T(p, q)` is the point `q + p·i`.
`⊕` is addition, `⊗` is multiplication, `-x` is the complex conjugate and `-_x` is the negative, exactly:
`GaussianPosition.ringEquiv : GaussianPosition ≃+* ℤ[i]`. The four seeds are exactly the pairs `⊗` can
undo (`exists_otimes_eq_zero_iff`).

**Fraction arithmetic is a wheel** (`T/Wheel.lean`). `(T, 0, 1, +, *, /)` satisfies every wheel axiom at
coordinate equality (`isWheel`). It is Carlström's wheel of fractions over ℤ with `S = {1}`, the choice
that identifies nothing. The wheel's bottom element `0/0` is `0ω`, and so is `0·ω` (`bottom_eq`,
`zero_times_omega`). `0ω` absorbs under `+`, `*` and `⊗`, is the identity of `⊕`, and is the only pair all
three inverses leave fixed (`zeroOmega_*`, `fixed_by_all_inverses_iff`).

**The mediant with `+` is the dual numbers, and with `*` it is ℤ × ℤ** (`T/Dual.lean`). Under the reading
`T(p, q) ↦ q + p·ε`, `+` is dual-number multiplication: `(b + aε)(d + cε) = bd + (ad+bc)ε`, which is
`T(ad+bc, bd)`. `0` is the unit, `ω` is `ε` (`ω + ω = 0ω`), and `-x` is the dual conjugate
(`DualPosition.ringEquiv`). `*` is coordinatewise, so `⊕` and `*` are ℤ × ℤ (`ProdPosition.ringEquiv`).
`(x ⊕ y) + z = (x + z) ⊕ (y + z)` holds exactly (`oplus_plus`), where `+` over `*` needs a scale.

**Every quadratic ring is one product** (`T/Quadratic.lean`). Read `T(p, q)` as `q + p·ω` with
`ω² = a + b·ω`. Then `qtimes a b (T(p,q)) (T(r,s)) = T(ps + rq + b·pr, qs + a·pr)` makes `(T, ⊕, qtimes a b)`
Mathlib's `QuadraticAlgebra ℤ a b`, for every `a` and `b`, by the same map (`QuadPosition.ringEquiv`).

| `ω²` | ring | discriminant | in T |
|---|---|---|---|
| `−1` | Gaussian integers ℤ[i] | `−4` | `⊗` (`otimes_eq_qtimes`) |
| `0` | dual numbers ℤ[ε] | `0` | `+` (`plus_eq_qtimes`) |
| `1` | split-complex integers ℤ[j] | `4` | `⊚` (`splitTimes`) |
| `ω` | ℤ × ℤ | `1` | `*`, read as `q + (p − q)·ω` (`ProdPosition.quadEquiv`) |
| `−1 − ω` | Eisenstein integers ℤ[ζ₃] | `−3` | `qtimes (-1) (-1)` |

The complex, dual and split-complex numbers are the rows with `b = 0`. `*` is not the split-complex
product over ℤ: its ring has the idempotent `ω`, and ℤ[j] has none but `0` and `1` (`split_not_prod`).
The two agree only once 2 is invertible.

**Three of the rows are Clifford algebras** (`T/CliffordPairs.lean`). With `⊕` as addition, `⊗` is Cl(0,1),
`⊚` is Cl(1,0) and fraction `+` is Cl(0,0,1), each over ℤ with nothing quotiented: `ω` is the generator, `-x`
is the grade involution, and the residue `x · (-x)` leaves is the Clifford norm `q² − a·p²` (`toCl_otimes`,
`toCl_splitTimes`, `toCl_plus`, `toCl_omega`, `toCl_neg`, `toCl_mul_involute`). `*` is none, for any form on any
module, since a Clifford algebra over ℤ reaches only the pairs of one parity in ℤ × ℤ (`prod_not_clifford`);
with 2 invertible it is Cl(1,0) (`prodEquiv`). Every row, `*` included, is the *even part* of a Clifford
algebra on two generators, for the form `x² + b·xy − a·y²`, with `ω = e₁e₂` (`evenEquiv`, `prodEvenEquiv`).

A pair whose product commutes has no second generator over ℤ: `C(C, C)`, and every
pair of Gaussian integers with `ω² = a`, the tessarines' ring among them, is a Clifford algebra over ℤ[i] and
none over ℤ (`Nested/CliffordPairs.lean`, `CC.toCl_otimes`, `lineEquiv`, `gaussian_not_clifford`). Twisting
`C(C, C)` by the conjugation gives Cl(0,2) (`CC.twistEquiv_twist`). Operations on
pairs do anticommute. `Q`'s two undos, `T(q, p)` and `T(−p, q)`, cancel under `⊕` when taken in the two orders
(`reciprocal_neg_anticomm`), and they generate all of Cl(2,0) (`undoHom_injective`).

**The parallel sum is `+` through the reciprocal** (`T/Parallel.lean`). Of the power sums
`(xⁿ + yⁿ)^(1/n)`, two stay on the integer pairs: `n = 1`, which is `+`, and `n = −1`, the rule for
resistors in parallel, `x ∥ y = T(ac, ad + bc)` (`reciprocal_par`). `(T, ⊕, ∥)` is ℤ[ε] again with `0` and
`ω` exchanged (`ParPosition.ringEquiv`), and the reciprocal is a ring isomorphism onto it from `(T, ⊕, +)`
(`ParPosition.reciprocalEquiv`).

**Every other power sum leaves the pairs** (`T/PowerSum.lean`). Read exactly, `z` is a power sum of `x`
and `y` when `zⁿ = xⁿ + yⁿ` on the coordinates (`IsPowerSum`). At `n = 1` and `n = −1` that is one pair,
`x + y` or `x ∥ y`, for every `x` and `y`. At every other `n`, `1ⁿ + 1ⁿ = T(2,1)` is no pair's `n`th power,
and no pair but `0ω` has an `n`th power at its ratio (`not_isPowerSum_one_one`, `sameRatio_one_one`),
because `pⁿ = 2qⁿ` forces `p = q = 0` (`pow_eq_two_mul_pow`). So `+` and `∥` are the only power sums
defined for every pair (`forall_isPowerSum_iff`). Some pairs stay at other exponents: `3² + 4² = 5²`
(`isPowerSum_two`). At `n = 3` and `n = 4` a power sum is a pair only where one numerator is zero, which
is Fermat's Last Theorem at those exponents (`isPowerSum_three`, `isPowerSum_four`). At every `n ≥ 3` the
same statement is Fermat's Last Theorem itself, which Mathlib does not have (`isPowerSum_trivial_of_flt`).

## Every product is a family of Möbius transformations

`T/Transform.lean`. A Möbius transformation of the ratio, `p/q ↦ (αp + βq)/(γp + δq)`, is a 2×2 integer
matrix acting on the pair (`act`), and composing two multiplies their matrices (`act_mul`). These are
exactly the maps that respect `⊕` (`eq_act_of_oplus`). The reciprocal, `-x`, `-_x` and a quarter turn
are among them. Multiplying by a fixed `y = T(r, s)` is one too:

| product | multiply by `T(r, s)` | `trace² − 4·det` | type | fixed points |
|---|---|---|---|---|
| `⊗` | `[[s, r], [−r, s]]` | `−4r²` | elliptic | none but `0ω` |
| `+` | `[[s, r], [0, s]]` | `0` | parabolic | `ω`'s ray |
| `⊚` | `[[s, r], [r, s]]` | `4r²` | hyperbolic | the light lines |
| `*` | `[[r, 0], [0, s]]` | `(r − s)²` | hyperbolic | the two axes |
| `∥` | `[[r, 0], [s, r]]` | `0` | parabolic | `0`'s ray |

For the whole family `ω² = a + b·ω`, the determinant of multiplying by `y` is `y`'s norm (`det_qmat`),
and the discriminant is `y.p²·(b² + 4a)` (`disc_qmat`). So the ring's type is the type of all its
non-scalar elements. A ray is fixed exactly when `det(x, x·y) = y.p·N(x)` is zero (`det_qtimes_self`), so
the fixed points are the rays of the zero divisors.

**Sandwiches.** Carrying a product through a bijection and back, `g⁻¹(g x · g y)`, keeps commutativity,
associativity and, when `g` respects `⊕`, distributivity over `⊕` (`sandwich_comm`, `sandwich_assoc`,
`sandwich_oplus`).
- `∥` is `+` through the reciprocal (`par_eq_sandwich`).
- `*` is `qtimes 0 1` through `T(p, q) ↦ T(p − q, q)` (`times_eq_sandwich`).
- The light-cone map, of determinant 2, takes `⊚` into `*` (`lightConeMap_splitTimes`). It is a
  homomorphism and not an isomorphism, which is `split_not_prod` again.

Conjugating by an invertible matrix keeps every discriminant (`disc_conj`), so a sandwich moves a
product's fixed points and keeps its type. The model's `E` is the complex Cayley transform. It sends `⊗` to
multiplication on the unit circle, since `z(x ⊗ y) = z(x) ⊗ z(y)` and `N(x ⊗ y) = N(x)·N(y)`
(`doubleAngle_otimes`, `norm_otimes`).

## Where classical formulas collapse

**`⊗` is tangent addition, without the collapse** (`T/TangentAddition.lean`). Written with fraction
arithmetic, `tan(α + β) = (x + y)/(1 − x·y)` is `x ⊗ y` with both coordinates multiplied by `x.q · y.q`
(`tanAdd_eq`). So it lands on `0ω` exactly when a denominator is zero (`tanAdd_eq_zeroOmega_iff`), while
`⊗` lands on `0ω` only from `0ω` (`otimes_eq_zeroOmega_iff`). At a quarter turn the classical formula
forgets the other angle entirely, and `⊗` forgets nothing (`quarterTurn_contrast`). For example,
`ω ⊗ 1 = _1`, where the formula gives `0ω`. A quarter turn in the *result* is not a collapse:
`tan(45° + 45°)` gives `T(2,0)` both ways. Where `x.q · y.q < 0`, the formula's answer is on the opposite
ray: `_1 ⊗ 1 = T(0,-2)`, at 180°, where it gives `T(0,2)`, at 0°.

**`⊚` is velocity addition, in the same way** (`T/Velocity.lean`). `(u + v)/(1 + u·v)`, with `1` as the
speed of light, is `x ⊚ y` scaled by `x.q · y.q` (`velAdd_eq`). The formula divides by zero in three
places:
- `uv = −1` is a pole, not a collapse, and both sides answer `T(k, 0)`.
- An argument with `q = 0` collapses the formula to `0ω`, and `⊚` loses nothing (`infinity_contrast`).
- The two light lines are `⊚`'s own zero divisors. In light-cone coordinates `(q + p, q − p)` it
  multiplies coordinatewise (`lightCone_splitTimes`), so `x ⊚ y = 0ω` exactly when each light-cone
  coordinate is zero in one of the two (`splitTimes_eq_zeroOmega_iff`). `1 ⊚ -1 = 0ω` is `c` plus `−c`,
  where the classical formula is `0/0` too.

`1 ⊚ y` is a multiple of `1` for every `y` (`one_splitTimes`): light plus any velocity is light.

**The parallel sum's two classical forms differ.** `1/(1/x + 1/y)` is `∥` exactly, and `xy/(x + y)` is
`∥` scaled by `x.q · y.q` (`parAdd_eq`). So the second collapses against an open circuit, where
`ω ∥ y = y` (`open_contrast`).

## Loss and recovery

Given a result and one operand, when does the other come back exactly? (`T/Recovery.lean`)

| operation | the other operand comes back exactly when the known one is |
|---|---|
| `⊕` | anything |
| `⊗` | anything but `0ω` |
| `+` | a pair with a non-zero denominator |
| `*` | a pair with neither coordinate zero |
| `⊚` | a pair off the light lines, `p² ≠ q²` (`splitTimes_recoverable_iff`) |
| `∥` | a pair with a non-zero numerator (`par_recoverable_iff`) |

Where it doesn't come back, every operand has a distinct partner that gives the same result. So the loss
is the operation being ambiguous there, not an inverse that is too weak.

**One norm decides every row but `⊕`** (`T/Norm.lean`). The other operand comes back exactly when `k`'s
norm is non-zero (`recoverable_iff_norm`), and `k` has an inverse exactly when the norm is `±1`
(`exists_inverse_iff_norm`).

| product | norm of `k` | has an inverse exactly at |
|---|---|---|
| `⊗` | `p² + q²` | the four seeds (`exists_otimes_eq_zero_iff`) |
| `+` | `q²` | every `T(p, ±1)` (`exists_plus_eq_zero_iff`) |
| `⊚` | `q² − p²` | the four seeds again (`exists_splitTimes_eq_zero_iff`) |
| `*` | `pq` | `1, _1, -_1, -1` (`exists_times_eq_one_iff`) |
| `∥` | `p²` | every `T(±1, q)` (`exists_par_eq_omega_iff`) |

The same norm decides where each ring's exact inverse fails one level up (`Nested/QuadPoint.lean`, in
[Two readings, and the inverse one level up](tower.md#two-readings-and-the-inverse-one-level-up)).

**Every product loses at most one integer** (`T/Loss.lean`). Against `k ≠ 0ω` of norm zero, a result
`r = x · k` satisfies `k.p · r.q = k.q · r.p`, so the whole result is its numerator, one linear form in
`x` (`qtimes_eq_qtimes_iff`). Keeping `x.p` beside it gives `x` back (`qtimes_recover_with_numerator`).

| product | against | keeps | loses |
|---|---|---|---|
| `+` | `T(c, 0)` | `x.q` | `x.p` |
| `⊚` | `T(c, c)` | `x.q + x.p` | `x.q − x.p` |
| `⊚` | `T(c, −c)` | `x.q − x.p` | `x.q + x.p` |
| `*` | `T(c, 0)` | `x.p` | `x.q` |
| `*` | `T(0, c)` | `x.q` | `x.p` |
| `∥` | `T(0, c)` | `x.p` | `x.q` |

Against `0ω` every product loses both integers.

**`*` is the only product with projections** (`T/Projection.lean`). In the family `ω² = a + b·ω`, an
idempotent other than the zero and the unit exists exactly when `b² + 4a = 1` (`qtimes_idempotent_iff`).
That is ℤ × ℤ, where `ω` and `0` split a pair into its coordinates: `(x * ω) ⊕ (x * 0) = x`
(`times_omega_oplus_times_zero`). What `*` loses against a pair on an axis is exactly one projection, and
keeping the other gives the operand back (`times_recover_with_complement`).
