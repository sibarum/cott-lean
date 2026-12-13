# Zero, cancellation and roots: Z, E, B and X

Part of the [cott-lean documentation](../README.md#documentation).

Three objects built on the unquotiented pair: `Z(p, q) = p·0^q`, a coefficient and an order of zero, with
its logarithm `E` and the ratio of logarithms `B`; the residual that an exact cancellation leaves; and
`X(p, q) = p·√q`, the same idea with the base moved instead of the order. These continue
[the pair and its readings](readings.md).

## Z(p, q) = p·0^q, E(p, q) = q + log₀ p and B(p, q) = log_p q

`T/ZeroAlgebra.lean`. In all three `p` is the coefficient and `q` the order of zero. `Z` is the value, `E`
its logarithm in base `0`, and `B` the ratio of two of those logarithms. No operation is chosen; each is
derived, then located among traction's products.

| statement | Lean |
|---|---|
| `Z`'s order is an unquotiented pair `(a, b)`, not a ratio, added with fraction `+`: a monoid, not a group, since `(a, b) + (−a, b) = (0, b²)`; whole orders stay whole | `OrderPair`, `OrderPair.nsmul_whole`, `Z.pow_def`, `Z.zero_pow` |
| `0^(p, q) = Z(1, (p, q))` for every pair, `ω = (1, 0)` and `Ω = (0, 0)` included; the product law holds with no condition, so `0^ω·0^ω = 0^Ω`; nothing reduces, `0^(1, 2)·0^(1, 2) = 0^(4, 4) ≠ 0^(1, 1)`; the reciprocal law does not hold of the value, `0^(a, b)·0^(−a, b) = 0^(0, b²)`, and holds through the ratio quotient | `zeroPow`, `zeroPow_mul`, `zeroPow_whole`, `zeroPow_omega_add_omega`, `zeroPow_half_mul_half`, `zeroPow_four_four_ne`, `zeroPow_mul_neg`, `ratio_zeroPow_mul_neg` |
| two orders with `b = 0` add to `Ω` whatever they were, as `L`'s two infinite scales add to `0 : 0`, and `Ω` absorbs every order; so `0^Ω` is idempotent and not `1`, and `0^Ω·x = 0^Ω·y` exactly when `x` and `y` have one coefficient: multiplying by `0^Ω` is the coefficient quotient, which reads `0`, `ω` and `1` alike; neither the ratio nor the direction quotient reads `0^Ω` | `OrderPair.Omega`, `OrderPair.infinite_add`, `OrderPair.Omega_add`, `zeroPow_Omega_mul`, `zeroPow_Omega_idem`, `zeroPow_Omega_mul_eq_iff`, `zeroPow_Omega_forgets`, `zeroPow_Omega_readings` |
| a power of a coefficient-`1` monomial multiplies its order pair coordinatewise, so `0^(−1, 2) = ω^(1, 2)` as values; on whole orders that is the product, off them not | `monoPow`, `zeroPow_neg_half`, `monoPow_whole`, `monoPow_ne_mul_self` |
| two quotients of the pair: ratio (`k ≠ 0`, which makes it a ratio, read as `a/b`) and direction (`k > 0`, the half-plane in the coefficient's sign). They part at `0^(−1, −1)`, `0` against `−0`; the axis rules of `T/Bases.lean`'s `zeroPow` are the direction's values; each lands in its own type and an order with `b = 0` has no value; through the ratio the product law holds with no condition, through the direction where both orders have a value, and at `b = 0` the direction breaks it | `Z.ratio`, `Z.direction`, `ratio_zeroPow_smul`, `direction_zeroPow_smul`, `ratio_ne_direction`, `direction_axes`, `direction_axis_iff`, `ratio_mul`, `direction_mul`, `direction_mul_fails` |
| `Z`'s product is the exponent law; `+` distributes on equal orders, and through the ratio quotient the sums make the Laurent polynomials with rational powers, which keep the coefficient and the order's value and no more, with `0·ω = 1` | `toLaurent_mul`, `toLaurent_add_same`, `toLaurent_injective`, `toLaurent_not_injective`, `toLaurent_omega` |
| where `0` stands for a unit `u`, `Z(p, (n, 1)) ↦ p·u^n` is multiplicative on whole orders; under `⊗` it sends `0` to traction's `ω` | `toUnit_mul`, `gauss_zero` |
| under `⊗`, `0² = −1` and `0⁴ = 1`; under `⊚`, `0² = 1`. Under `+` and `*` the element is not invertible, so negative orders have no image | `gauss_two`, `gauss_four`, `split_two` |
| with `ln 0 = −ω`, zero's scale unit, and `0ω = 1`, `log₀ p = −0·ln p`, so `E(p, q) = q − 0·ln p` | `logZero_mul_lnZero`, `E_eq` |
| `Z`'s product is `E`'s `+`, `Z`'s power is `E`'s multiple, and `0ʳ·Z` adds `r` to `E`. `0 ↦ 1`, `ω ↦ −1`, `k ↦ log₀ k` | `E_add`, `Z.log_mul`, `E_nsmul`, `E_add_C`, `Z.log_zero`, `Z.log_omega`, `Z.log_ofInt` |
| on positive coefficients `E` keeps both the coefficient and the order | `E_injective` |
| `ln 0 = −ω`, never `0`. `log₀ 0 = ln 0 / ln 0` is an `ω/ω`, taken as `1` by `0·ω = 1` | `ln`, `logZero_zero` |
| nothing normalizes: `Z(0, q) ≠ Z(1, q + 1)`, though `E` reads both as the same value | `Z.coeff_zero_ne`, `E_zero`, `Z.log_coeff_zero` |
| against a coefficient `0`, `E`'s sum keeps the other coefficient, `E(0, m) + E(b, n) = E(b, m + n + 1)`; `Z`'s product evaluates `0·b = 0` in `ℤ` and drops `b`, so `log₀` is not a homomorphism there. That is where the `0/0` is lost, and `T/Residual.lean` closes it | `E_add_zero`, `Z.log_mul_coeff_zero_ne` |
| `E(q, 0) ÷ E(p, 0)` is a `0/0` whose `0` cancels to `B(p, q)`, and `B` composes | `E_eq_B_mul`, `B_mul_B` |
| as a direction, `E(q, 0) + i·E(p, 0) = −0·(ln q + i·ln p)` turns by `atan2(ln p, ln q) + π`: `0` keeps the direction, and the `−` of `ln 0 = −ω` is the half turn | `zeroRatio_arg` |
| the pair `p + 0q`: its `+` is `⊕`, and any product that distributes over `⊕`, takes out integer factors, commutes and has `0 = T(0,1)` as unit is `qtimes a b`, the rows `⊗`, `+`, `⊚` of `T/Quadratic.lean` | `eq_qtimes`, `otimes_eq_qtimes`, `plus_eq_qtimes`, `splitTimes` |
| with traction's own `0` and `1`, the unit must be `T(1,1)`, which is `*`'s. There `0` is idempotent and its reciprocal `ω` gives `0·ω = 0ω` | `one_times`, `zero_times_zero`, `zero_times_omega` |

So `Z` is the free ring on an invertible `0`. Each traction product on pairs is that ring, or `ℤ[0]` where
`0` has no inverse, with one relation imposed, `0² = a + b·0`. The relation is what the product loses of
`Z`.

`E` and `Z` are one object: `E = log₀ Z` and `Z = 0^E`, and `E`'s `+` is `Z`'s `·`, the way `L` turns the
multiplicative pair into an additive one. `E` has the shape of `p + 0q`, but a product of two `E`s
multiplies logarithms, so the products of `p + 0q` are not `E`'s operations. Dividing two `E`s of order `0`
is: it gives `B`.

Nothing here normalizes. `Z(0, q)` and `Z(1, q + 1)` stay different elements; only `E`'s value meets. The
`0/0` is lost in `Z`'s coefficient, which as an integer absorbs: `0·b = 0`. That is the zero side of
traction's own `0ω`, and the next section removes it.

## The residual of an exact cancellation

`T/Residual.lean`. `Z(0, 0)` and `Q(0, 0)` are the absence of a value, and nothing reaches them. `Z`'s
coefficient is an unreduced ratio, so `Z(a : b, n) = (a/b)·0ⁿ`. Products never make a coefficient `0`; the one
way in is an exact cancellation, and there the rule distributes over the operands: `x − x = (1 − 1)·x = 0·x`,
with `1 − 1` the invertible `0 = Z(1 : 1, 1)`. The residual keeps `x` and gains one order.

| statement | Lean |
|---|---|
| a product never makes a coefficient `0`, and is the exponent law on values | `mul_coeff_ne_zero`, `value_mul` |
| `x − x` is the residual `0·x`, one order up with `x` kept | `add_neg_self`, `cancel_eq` |
| its value depends only on the value of `x`, not on how `x` is written | `value_cancel_congr` |
| the residual over what cancelled is the zero; `0/0 = (x − x)/(y − y) = x/y` | `cancel_div_self`, `cancel_div_cancel` |
| without an exact cancellation `+` is the sum of values; when two different pairs cancel, either as coefficient gives one value, and the pair kept is history | `value_add`, `value_cancel_either` |
| reading the collapsed pair instead, `(0 : b²) ↦ Z(b², 1)`, cancels `3` and `6/2` to `1·0` and `4·0`: equal inputs, unequal values | `denominator_rule_ne` |
| `(1 + 1) − 1` cancels nothing exactly and gives `1`; `1 − 1` leaves the residual `0` | `add_add_neg`, `add_one_neg` |

So `+` counts exact cancellations and is not associative: `(1 + 1) − 2 = 0·2`, while `1 + (1 − 2) = 0·1`.
Grouping changes how many exact cancellations happen. Across orders `+` keeps the leading term, the lower
order.

**The loss is isolated, and the standard part restores it.** `T/ResidualProjection.lean`.

| statement | Lean |
|---|---|
| the standard part `st`, the coefficient at order `0`, carries `+` and `·` to `ℚ` on finite elements | `st_add`, `st_mul` |
| off an exact cancellation `+` is commutative, and at one order associative | `add_comm_of_noCancel`, `add_assoc_of_noCancel` |
| at one both fail: `1 − 1 = 0·1` but `−1 + 1 = 0·(−1)` | `add_not_comm`, `add_not_assoc` |
| `st` does not see the failures | `st_add_comm`, `st_add_assoc` |
| `·` distributes over `+` on values, exact cancellations included | `value_mul_add` |
| a projection carrying `+` to an associative operation sends `0·n` to `0·1` for every positive integer `n`; to a commutative one, `0·1` to `0·(−1)` | `forgets_cancelled`, `forgets_sign` |

So no lawful projection keeps what cancelled: `(n + 1) − (n + 1)` regroups as `n + (1 − (n + 1)) = n − n`.
What the residual holds is seen only by readings that are not associative.

The denominator rule that `denominator_rule_ne` sets aside is traction's own: `x + (−x) = T(0, q²)`
(`T.plus_neg_residue`) and `0·x = T(0, q)` (`T.zero_times`). So the residue `T/Residue.lean` attaches to
`x + (−x)` depends on how `x` is written, and the residual does not. The two files do not yet state this
link as a theorem.

The earlier zero files show that the zero `+` produces cannot be held: `Nested/Epsilon.lean` in a ring
(`additive_zero_erases`), `Nested/Hotel.lean` in a group (`Held.universal_invariant`), and
`Nested/NoRing.lean` isolates the group laws that force it (`left_distrib_zero`). `Residual`'s `+` is not a
group: `−x` is not an inverse and `+` is not associative, which is how it holds that zero.
`Float/Grade.lean` writes the same `(p/q)·0^z` and leaves an exact cancellation partial (`Res.add_cancel`);
the residual gives that case a value. `0/0` reads differently across them: `1` with one `ε`
(`TE.zero_div_zero`) and in `Float/Grade.lean` (`TZ.rewrite_pq`), and the ratio of what cancelled here
(`cancel_div_cancel`).

## X(p, q) = p·√q

`T/RootAlgebra.lean`. `p` is the coefficient and `q` the radicand. `√` halves the turn, and a positive number
is taken at the full turn `1`, not at `0`, so `√q = √|q|·1^(turn/2)` with the turn in `(0, 1]`. Then
`√1 = 1^½ = −1`, as `oneTurn_half` already has it, and `√−1 = 1^¼ = i`. Every root has its turn in `(0, ½]`,
and `1` itself is `X(−1, 1)`. Nothing normalizes: `X(2, 1) ≠ X(1, 4)`, though both read `−2`.

| statement | Lean |
|---|---|
| `√1 = −1`, `√−1 = i`; `√q = −√|q|` for `q > 0` and `i·√|q|` for `q < 0` | `rt`, `rt_one`, `rt_negOne`, `rt_of_nonneg`, `rt_of_neg` |
| `√m·√n = σ·√(mn)`, with `σ = 1` exactly when both radicands are negative, `−1` otherwise | `rt_mul` |
| so the product that reads exactly is `X(a, m)·X(b, n) = X(σ·ab, mn)`, with unit `X(−1, 1)`; its square reads `p²q` | `val_mul`, `one_mul`, `val_one`, `val_sq` |
| it commutes, and is associative on non-zero radicands | `mul_comm`, `mul_assoc_of_ne` |
| at a radicand `0` grouping loses the sign of `i·i`: `(X(1, 0)·i)·i = X(1, 0)`, `X(1, 0)·(i·i) = X(−1, 0)`, both `0` | `mul_assoc_fails` |
| no sign `σ(m, n) = ±1` gives a product that both reads exactly and associates | `no_exact_assoc` |
| `X(−1, 0)` is idempotent: the radicand evaluates `0·0 = 0`, as traction's `0` under `*` | `zero_mul_zero`, `val_radicand_zero` |
| `Z`'s `0^½ = 0^(1, 2)` is not: it squares to `0^(4, 4)`, read `0¹` by the ratio quotient, and that is neither `0` nor `0^½` as a value | `sqrtZero_as_zeroPow` |
| `+` distributes on equal radicands | `val_add_same` |
| `ℤ[√n]` reads into `ℂ` multiplicatively by `ω ↦ √n = X(1, n)` | `ofQuad_add`, `ofQuad_mul`, `ofQuad_omega` |
| a pair through its row's root: `⊗` gives `C = q + i·p`, `⊚` gives `D = q − p`, `+` gives `q` alone | `row`, `row_otimes`, `row_split`, `row_plus` |
| the scale is `log_q (p·√q) = ½ + B(q, p)`, and `X(p, q) = q^(½ + B(q, p))·1^½` | `logb_val`, `val_eq_rpow` |

The sign is a branch: the turn is defined modulo `1`, so its half only modulo `½`, and two halves summed can
leave `(0, ½]`. Where the radicand is `0` there is no turn to halve, and the sign has nowhere to live, which
is why no choice mends associativity there. That is `X`'s loss, at its radicand, as `Z`'s is at its
coefficient: `X`'s product evaluates `0·0 = 0`, while `Z`'s `0^½ = 0^(1, 2)` squares to `0^(4, 4)`, which is
`0¹` only through the ratio quotient (`sqrtZero_as_zeroPow`).

`ω` of the `qtimes` row `ω² = n` is `X(1, n)`: traction's `⊗`, `+` and `⊚` are the rows `√−1`, `√0` and `√1`,
and read through their root they give `C`, the denominator and `D`. `√1 = −1` is what makes `⊚`'s reading
`D` rather than `S`. `Z(p, n) = p·0ⁿ` fixes the base at `0` and moves the order; `X(p, q) = p·q^½` fixes the
order at `½` and moves the base, and `B` relates them.
