# The tower: quotients, division, and a second level

Part of the [cott-lean documentation](../README.md#documentation).

Why division has to come from pairs of pairs, what that level gives each ring, and the four ways to nest the
ratio and complex readings, up to the bicomplex numbers, which are the tessarines of
[AlgebraicPhysics](../AlgebraicPhysics/docs/tessarines.md).

**The mediant survives no quotient** (`T/Quotient.lean`). For every multiplicative set `S` the quotient
`s·x ~ t·y` is a wheel (`Q.isWheel`), and `+`, `*`, `/`, `-`, `-_` and `⊗` survive it. `⊕` survives only
`S = {1}`, which identifies nothing, and `0 ∈ S`, which identifies everything (`oplus_respects_iff`).

**The mediant and division cannot share an equality** (`T/NoDivision.lean`). Take any equivalence that
`⊕` and a product both respect, in which every pair other than `0ω` has an inverse. It identifies every
pair with every other (`no_division_with_oplus`, for all five products). So division for the `⊕` rings
has to come from the level above.

**A pair of pairs** (`CottLean/Nested/Basic.lean`). `T2(p, q)` is a traction whose coordinates are
tractions, under fraction arithmetic. `T` sits inside it as `T(a,b) ↦ T2(T(a,1), T(b,1))`, respecting `+`,
`*`, `-` and the reciprocal exactly (`of_plus`, `of_times`, `of_neg`, `of_reciprocal`). The projection
`flatten` reads `T2(A, B)` as `A / B`. It respects `*`, `-` and the reciprocal, and `+` up to one residue
(`flatten_plus`), exactly on the image of `T`. With `B` fixed it is the Möbius transformation
`[[B.q, 0], [0, B.p]]` of the numerator (`flatten_eq_act`), so dividing by `B` respects `⊕`, and the
numerator comes back exactly when `B` is off both axes (`flatten_recoverable_iff`).

**`p/0 = tan(arg(p·i))`** (`CottLean/Nested/DivZero.lean`). This is the model's first line at `q = 0`. For
an integer `p` it sees only the sign, `arg(p·i) = ±π/2`, and in Lean it answers `0`
(`tan_arg_intCast_mul_I`). For a pair it is the quarter turn `p ⊗ ω = T(b, −a)`, and `tan` of it is the
perpendicular slope `−b/a` (`tan_arg_mul_I`). It loses nothing (`divZero_injective`), so at a zero
denominator it keeps the numerator that `flatten` drops (`divide_zero_injective`). Only `⊗ −ω` undoes it,
not `· 0`. On parallel lines, Cramer's numerator runs along both lines (`along_line_of_parallel`). The rule
answers along the normal instead (`rule_normal_of_parallel`): the `·i` is one quarter turn too many once
`p` is already a pair. Without it, `p/0 = p` read by `tan(arg p)` is the point at infinity of homogeneous
coordinates, and the parallel-lines results are the projective-geometry ones: this section restates prior
art rather than extending it. What it adds is that the two rules agree on integers, since `n` over zero is
the pair `T(n, 0)` (`tan_arg_divAlong_intCast`), so the `·i` of the model's first line is the step from an
integer over zero to a pair. The rule without it lies along parallel lines
(`divAlong_along_of_parallel`), and its slope is the meeting point's wherever the lines do meet, so it
answers the same on both sides of `D = 0` (`slope_meet_eq_tan_arg_divAlong`).

**A pair of pairs of pairs** (`CottLean/Nested/T3.lean`). `T3(P, Q)` has `T2` coordinates under the same
fraction arithmetic. `T2` embeds respecting every operation, and a flat pair taken two levels up over unit
denominators computes exactly what the flat pair does (`flatten2_plus_of_of`). The projection
`flatten : T3 → T2` respects all but `+`, and `+` survives up to the same law as one level down, moved up a
level: both coordinates are multiplied by the pair `x.q.q · y.q.q` where below they were multiplied by an
integer (`flatten_plus`). Down to `T` the two residues compound (`flatten2_plus`). Read in one step, the
numerator is the product of the leaves an even number of denominator steps down and the denominator of the
odd ones (`flatten2_def`). With `Q` fixed, the numerator comes back only when all four integers of `Q` are
non-zero (`flatten_recoverable_iff`), where level 2 needed two.

**Starting from all ones** (`CottLean/Nested/Ones.lean`). `· 1` is the identity at every depth, and in `T`
`+ 1` loses nothing (`plus_one_injective`). From `T2` on, `+ 1` erases: `X` comes back from `X + 1`
exactly when the denominator `X.q` is off the axis of `ω` (`T2.plus_one_recoverable_iff`). In particular
`a/ω + 1 = ω/ω` for every `a` (`T2.held_plus_one`), so the held form of `a · 0` does not survive adding
`1`. `1 + (−1) = 0` at every depth, and then `0 ·` erases exactly one integer, the leaf reached by taking
the numerator at every step: one of two, four and eight in `T`, `T2` and `T3` (`T3.zero_times`).

**A zero that adds a layer** (`CottLean/Nested/Epsilon.lean`). Let a component that meets a zero gain a
layer, `(a, b) · (0, 1) = ((0, a), b)`, and read an inner pair `(x, y)` as `x + ε·y`. The layers are then
Horner form, and holding is multiplying by `ε` (`Nest.eval_hold`). `TE` is `T` over `ℤ[ε]`: `T` sits inside
exactly, `x · 0` is the rule (`of_times_zero`), and neither `· 0` nor `· ω` loses anything
(`times_zero_injective`). `0 · 0` is not `0` (`zero_sq_not_equiv`), and `x · 0 · ω` is `x` again
(`times_zero_times_omega`). A common `ε` cancels exactly (`cancel_step`), and once the denominator is
non-zero at `ε = 0`, setting `ε = 0` respects `+`, `·` and `−` and gives the classical value (`st_plus`,
`st_of`). The zero that `+` produces, `1 + (−1)`, cannot be held, since in any ring `a · 0 = b · 0`
(`additive_zero_erases`). `T/Residual.lean` holds it with a `+` that is not a group (see
[The residual of an exact cancellation](zero.md#the-residual-of-an-exact-cancellation)). With one `ε`, `0/0 = 1`
(`zero_div_zero`). This is the formal infinitesimal of
`ℚ(ε)`, and the standard part is `ε → 0`; what the model adds is that its nested pairs, read by Horner, are
the rule.

**Which laws make `m · (n − n)` erase `m`** (`CottLean/Nested/NoRing.lean`). In an additive group, the one
instance `m · (0 + 0) = m·0 + m·0` of left distributivity forces `m · 0 = 0` (`left_distrib_zero`), and so
does distributing over any cancelling sum with the sign rule (`cancel_sum`). On the right, `z + z = z` gives
`2 · z = 1 · z` (`right_distrib_zero`). And a multiplication that agrees with a field's away from `0` and
loses nothing has `0 · m = 0` (`field_no_room`): the zero needs an element the field does not have.

**Room for the zero** (`CottLean/Nested/Hotel.lean`). Take a field and a corridor of distinct non-zero
elements `e 0, e 1, …`, in the model `ε, ε², …`. The carrier is the non-zero elements under the field's `·`,
and `+` is the field's moved one room along the corridor: `0 ↦ e 0`, `e k ↦ e (k + 1)`. Both are commutative
groups. `n + (−n) = 0` erases `n` (`Held.universal_invariant`), while multiplying by any element, the zero
included, loses nothing (`Held.mandate`), `0 · 0 ≠ 0`, and the zero has an inverse. Distributivity fails
(`Held.not_left_distrib`, as it must), holds wherever every value is off the corridor
(`Held.distrib_of_plain`), and holds after the standard part, which respects both `+` and `·` on finite
elements (`Held.st_add`, `Held.st_mul`, `Held.st_distrib`). The Laurent series over `ℚ` are a model
(`laurent`, `laurent_infinitesimal`).

## Two readings, and the inverse one level up

**The two readings agree on ℤ and nowhere else** (`T/Readings.lean`). Of the six readings, the integer
arithmetic of `T` is built on two, `Q` and `C`. The integer `n` is `T(n, 1)` in the ratio reading and
`T(0, n)` in the complex reading. Each copy respects its own reading's operations
(`ratioInt_plus`, `ratioInt_times`, `complexInt_oplus`, `complexInt_otimes`). The maps between them are
written in the model's operations, `0 / x` one way and `1/y ⊕ 0` the other, and they invert each other on
the integers (`toComplex_ratioInt`, `toRatio_complexInt`). `T(0, 1)` is in both copies, as the ratio `0`
and the complex `1`, and no other pair is (`ratioInt_eq_complexInt_iff`). The readings are not
isomorphic. No injective map takes `+` to `⊕`, since `ω + 0 = ω + 1` and `⊕` cancels
(`not_plus_embeds_oplus`). No injective map takes `*` to `⊗`, since `ω * 0` and `0 * ω` are both `0ω`
and ℤ[i] has no zero divisors (`not_times_embeds_otimes`).

**The complex reading has no inverse of its own.** `1/(q + p·i) = (q − p·i)/(p² + q²)`, and a Gaussian
integer has nowhere to keep the denominator. `T/Drift.lean` carries both readings side by side with the
conjugate standing in for the inverse. The gap between the two sides is additive and obeys a product rule
(`drift_add`, `drift_mul`), and most of it is the missing denominator.

**With ratio coordinates the inverse is exact** (`Nested/Point.lean`). Read `T2(A, B)` as the point
`B + A·i`, with `A` and `B` ratios. `⊕` and `⊗` are the flat formulas with `T`'s `+`, `*` and `-` inside
each coordinate. On values they are the sum and product of ℚ(i), and
`1 / T2(T(a,b), T(c,d)) = T2(T(−a·b²·d², b·D), T(c·b²·d², d·D))` with `D = a²d² + b²c²` is its inverse
(`val_oplus`, `val_otimes`, `val_pointInv`, `pointInv_eq`). Multiplying back gives
`T2(T(0, k), T(k, k))` with `k = (b·d·D)²`: `1`, scaled by one integer, over the residue `T(0, k)`
(`otimes_pointInv`). `k` is zero exactly when a coordinate has a zero denominator or the point is zero
(`inverse_residue_eq_zero_iff`). A Gaussian integer gets the inverse it lacked, `(q − p·i)/(p² + q²)`
(`pointInv_ofPoint`). A flat ratio `x = T(p, q)`, read as the real point `T2(0, x)`, gets `T`'s
reciprocal scaled by `p·q` (`pointInv_ofRatio`). So the complex inverse collapses to `0ω` exactly where
`* x` cannot be undone in the ratio reading (`pointInv_collapses_iff_times_ambiguous`). At `1/0` the
ratio reading answers `ω` and the point reading `0ω` (`pointInv_ofRatio_zero`).

**Every quadratic ring, the same way** (`Nested/QuadPoint.lean`). Read `T2(A, B)` as `B + A·ω` with
`ω² = a + b·ω`. Write `A = T(u, v)` and `B = T(s, t)`. The norm with the denominators cleared is
`M = s²v² + b·uvst − a·u²t²`. The inverse, the conjugate `(B + b·A) − A·ω` over the norm, is
`T2(T(−u·v²·t², v·M), T((sv + but)·v·t², t·M))` (`qinv`). At `ω² = −1` the product and inverse are
`Point`'s, coordinate for coordinate (`qmul_gaussian`, `qinv_gaussian`). For every `a` and `b`:

- `z · (1/z) = T2(T(0, k), T(k, k))` with `k = (v·t·M)²` (`qmul_qinv`).
- `k` is zero exactly at a zero denominator or a zero norm (`qinv_residue_eq_zero_iff`).
- On integer points `M` is the flat norm, so the inverse collapses exactly where the flat product cannot
  be undone (`qinv_ofPoint_collapses_iff`): only at `0ω` for `⊗`, on the light lines for `⊚`, and at
  `q = 0` for the dual numbers.
- Read into `QuadraticAlgebra ℚ a b`, the product is the ring's, and the inverse is its inverse wherever
  the denominators and the norm are non-zero (`qval_qmul`, `qval_qinv`).

**ℚ(i) as a ratio of complex numbers** (`T/Over.lean`, `Nested/RatioPoint.lean`). `TOver R` is `T`'s
value-position formulas over any commutative ring. Over ℤ it is `T`, with each operation carried across
as `rfl` (`ofT_plus` and the rest). Over the Gaussian integers it is `T(C, C)`, a ratio `z / w`, holding
the same values as `C(T, T)` above. On values `·` and the reciprocal are ℚ(i)'s product and inverse, and
so is `+` where both denominators are non-zero (`val_times`, `val_reciprocal`, `val_plus`). Two maps
connect the constructions. `rationalize` multiplies through by the conjugate of the denominator,
`z·w̄ / N(w)`. `combine` puts both coordinates over one denominator, `(cb + ad·i) / (bd)`. Both keep every
finite value (`val_rationalize`, `val_combine`), and the two inverses agree through them
(`val_rationalize_reciprocal`). Neither is the identity on coordinates. Each round trip multiplies the
coordinates by a residue (`combine_rationalize`, `rationalize_combine`).

**What each construction keeps** (`Nested/Compare.lean`). Asking `Recovery`'s question of both:

| | `C(T, T)`, a complex number of ratios | `T(C, C)`, a ratio of complex numbers |
|---|---|---|
| `+ k` undone exactly when | both denominators of `k` are non-zero (`oplus_cancel_iff`) | the denominator of `k` is non-zero (`plus_cancel_iff`) |
| `· k` undone exactly when | never (`otimes_never_injective`) | neither coordinate of `k` is zero (`times_cancel_iff`) |
| `1/x` | the conjugate over the norm | a swap |
| `x · (1/x)` | `1` scaled by `(b·d·D)²` | `1` scaled by `z·w` (`times_reciprocal_self`) |
| at infinity | an infinite coordinate beside a finite one | one point `z / 0` for every direction `z` |

The product of `C(T, T)` sees `c/d + (a/b)·i` only through `a·d`, `b·d` and `c·b` (`otimes_eq_int`). Four
integers go in and three come out. So a factor moves between the two coordinates without changing any
product (`otimes_transfer`), and `⊗ K` loses information against every `K`, `1` included. Where `K` is
finite with a non-zero norm, that is all it loses (`otimes_eq_otimes_iff`). Those three numbers are exactly
`combine`'s coordinates (`combine_eq_iff`), and `combine` carries `C(T, T)`'s product to `T(C, C)`'s, scaled
by its own denominator (`combine_otimes`). So `C(T, T)`'s product is `T(C, C)`'s, read through `combine`.
`rationalize` loses something else: it identifies `z / w` with `u·z / u·w` for each unit `u`
(`rationalize_eq_iff`, `rationalize_unit`). At infinity, `rationalize` sends every direction `z / 0` to
`T2(0ω, 0ω)` (`rationalize_infinite`). `combine` sends exactly the points with an infinite coordinate to a
zero denominator (`combine_q_eq_zero_iff`), and an infinite imaginary part drops the real part
(`combine_imag_infinite`).

**Complex coordinates: the bicomplex integers** (`Nested/Bicomplex.lean`). `C(C, C)` reads a pair of
Gaussian integers as the point `B + A·j`. It is `QuadraticAlgebra ℤ[i] (−1) 0` (`toQuad_otimes`), with two
square roots of `−1`. A flat point placed on the inner `i` and on the outer `j` carries `⊕` and `⊗` exactly
either way (`ofInner_otimes`, `ofOuter_otimes`), and the two placements differ (`inner_ne_outer`). Reading
`j` as `i` makes them coincide, so that reading is not injective (`evPlus_inner_eq_outer`,
`evPlus_not_injective`). Reading `j` as `i` and as `−i` together loses nothing (`ev_injective`), but the
pair does not reach `(1, 0)` (`ev_not_surjective`), as `split_not_prod` found for ℤ[j]. `(i·j)² = 1`, so
`(1 + ij)(1 − ij) = 0` (`zero_divisors`), and `T(p, q) ↦ C(p·i, q)` carries `⊚` to `⊗` (`ofSplit_otimes`).
Angle addition and velocity addition are one product here. The norm `B² + A²` is itself a Gaussian
integer, and `z ⊗ conj z` leaves it standing (`otimes_conj`). `⊗ k` can be undone exactly when it is
non-zero (`otimes_cancel_iff`), which fails on the light lines `B = ±i·A` (`nrm_eq_zero_iff`). Through each
placement it is that flat product's norm: `p² + q²`, `q² − p²` and `(q + p·i)²` (`nrm_ofOuter`,
`nrm_ofSplit`, `nrm_ofInner`).

**The bicomplex inverse** (`Nested/BicomplexRatio.lean`). `C(T(C, C), T(C, C))` gives each coordinate of
the bicomplex point its own denominator, a ratio of Gaussian integers, and uses `Point`'s formulas word for
word. Write `A = T(u, v)`, `B = T(s, t)` and `D = u²t² + v²s²`. The inverse is
`C(T(−u·v²·t², v·D), T(s·v²·t², t·D))` (`inv_eq`), and `z ⊗ (1/z)` is `1` scaled by one Gaussian integer
`k = (v·t·D)²` (`otimes_inv`), which is zero exactly at a zero denominator or `D = 0`
(`inv_residue_eq_zero_iff`). In `Point` the matching `D` is a sum of two squares, zero only at the zero
point. Here it factors as `(vs + i·ut)(vs − i·ut)` and is zero on the light lines `B = ±i·A`
(`den_eq_mul`, `den_eq_zero_iff`). The other three corners sit inside it:

- `C(C, C)` carries `⊕` and `⊗` across exactly (`ofCC_oplus`, `ofCC_otimes`). Its points get the inverse
  `(B − A·j) / (B² + A²)` (`inv_ofCC`), which collapses exactly where `C(C, C)`'s `⊗` cannot be undone
  (`inv_ofCC_collapses_iff`). The zero divisor `1 + i·j` gets `C(−i/0, 1/0)`, and multiplying back gives
  `C(0/0, 0/0)` (`otimes_zeroDivisor_inv`).
- `C(T, T)` carries `⊕`, `⊗` and its inverse across exactly (`inv_ofT2`), so `Point`'s `i` is this `j`.
- The inverse of a real `T(C, C)` value is its swap scaled by its residue `z·w` (`inv_ofTC`). That is the
  split `Point` found between its two inverses.

Read into the bicomplex numbers `QuadraticAlgebra ℂ (−1) 0`, `⊕` and `⊗` are their sum and product, and
`inv` is the inverse wherever the denominators and `D` are non-zero (`val_oplus`, `val_otimes`, `val_inv`).
The light lines are not a defect of the encoding. A finite point is a unit exactly when `D ≠ 0`
(`isUnit_val_iff`), and on the light lines `z · conj z = 0` (`val_otimes_conj`).

The four ways to nest the two readings:

| | ratio coordinates | complex coordinates |
|---|---|---|
| **read as a ratio** | `T(T, T)` = `T2`: a ratio of ratios, with values in ℚ | `T(C, C)`: ℚ(i); the inverse is a swap |
| **read as a point** | `C(T, T)`: ℚ(i); the inverse is the conjugate over the norm | `C(C, C)`: the bicomplex integers, with zero divisors on the light lines; over `T(C, C)` coordinates they get an exact inverse everywhere else |

**How the corners fit together** (`Nested/Embeddings.lean`). Every route up from flat `T` to
`C(T(C, C), T(C, C))` lands on the same point. A flat point goes through `C(T, T)` or through `C(C, C)`
(`face_point`), a point on the inner `i` through `C(C, C)` or `T(C, C)` (`face_inner`), and a flat ratio
through `C(T, T)` or `T(C, C)` (`face_ratio`). On real ratios `combine` is just the cast (`face_combine`),
while `rationalize` comes back only up to a residue (`rationalize_castT`). ℚ(i) sits in the top corner
twice: `ofT2` puts the imaginary part on the outer `j` and carries `⊗` exactly, and `ofTC ∘ combine` puts
the whole number on the inner `i` and carries `*` up to the residue `T(0, w₁·w₂)` (`ofTC_times`). The two
copies agree exactly on the real axis (`val_outer_eq_inner_iff`). Reading `j` as `i` identifies them, and
reading it as `−i` makes them complex conjugates (`evP_outer`, `evM_outer`). That is `Bicomplex`'s inner
and outer placement, one level up. Over ℂ the two readings of `j` together are a ring isomorphism from the
bicomplex numbers onto `ℂ × ℂ` (`split`). On the integers it is `Bicomplex`'s two evaluations
(`split_val_ofCC`), and the `(1, 0)` that ℤ misses is the value of `C(−i/2, 1/2)`, the idempotent
`(1 − i·j)/2` (`split_val_half`). With unreduced coordinates it is idempotent up to scaling every coordinate
by `8` (`otimes_half`). The light lines are the two axes of `ℂ × ℂ`: a finite point has `D ≠ 0` exactly when
neither evaluation is zero (`den_ne_zero_iff`), and the zero divisor `1 + i·j` goes to `(0, 2)`. Because of
the zero divisors, no injective map from `C(C, C)` to a domain is multiplicative
(`not_otimes_embeds_domain`). In particular none takes its `⊗` to flat `⊗` (`not_otimes_embeds_flat`).
