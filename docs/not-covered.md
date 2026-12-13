# Not covered

Part of the [cott-lean documentation](../README.md#documentation).

What the specification does not yet prove, and where a statement is prose only.

- `L` has `⊗` as its `+`, but its `×` is a power, a nested pair. That no flat pair operation multiplies
  it is not proved; `P`'s case is (`no_homogeneous_P_add`).
- `0^(0/0)` is the value `Z(1, Ω)` (`T.ZeroScale.zeroPow`). `Z`'s product reads it: multiplying by `0^Ω` is
  the coefficient quotient (`zeroPow_Omega_mul_eq_iff`), and two orders with `b = 0` land there as two infinite
  scales land on `0 : 0`. The ratio and direction quotients have no reading of it, and `T/Bases.lean`'s
  rotation reading has no rule (`zeroPow_zero_zero`). That `Ω` is zero's turn `0 : 0`, or Lean's `arg 0 = 0`,
  is prose only.
- A whole power of any `Z` is `Z`'s product (`Z.pow_def`). A power by an exponent pair is ruled on only at
  coefficient `1` (`monoPow`), since the coefficient would need the root.
- On real pairs `turn` is defined through Lean's `arg`, which is built from π. Only on integer pairs is it
  decided without π, by the winding count (`turnLt_iff_turn`), and that is for the upper half-plane.
- The `respected` column of `scripts/LawAtlas.lean`, whether each operation keeps the equivalence a
  pairing needs, is still a search result.
- Each operation's hyperoperation, the exponentials between operations, and rational exponents of every
  power but `⊗`'s, which `T/AnglePower.lean` has on the angle. These have been searched and worked by
  hand, but none of it is in Lean yet.
- The wheel axioms were checked against the statements on Wikipedia and nLab. Carlström's paper itself
  has not been read against them.
- The ratio reading's `*` is in the quadratic family only through another basis, so `Point`'s result for
  real ratios is proved on its own, not as a case of `QuadPoint`'s.
- The points at infinity of `T2`, in the terms `Compare` uses for the two constructions of ℚ(i).
- `T/Residual.lean`'s type does not exclude a coefficient `0`; the theorems that need it non-zero assume it.
  When two different pairs cancel, the residual keeps the first; the choice is history, not
  value (`value_cancel_either`), and it is what breaks commutativity (`add_not_comm`).
- `Residual`'s `add` keeps only the leading term across orders, so `value` is not additive there:
  `1 + 0·1` is `1`. Its cancellation test, `a·d + b·c = 0`, also fires when both denominators are `0`;
  `T/ResidualProjection.lean` excludes that with `WF`, `Residual.lean` does not. And `cancel_div_cancel`
  needs no hypotheses because Lean's `x/0` is `0`: with a zero coordinate in `y` both sides are that `0`.
- Associativity off an exact cancellation is proved at one order only; across orders it is not stated.
- `T.plus_neg_residue`'s `T(0, q²)` and `Residual.denominatorRule`'s `(0 : b²)` are the same pair, but
  `denominatorRule` is defined on its own, and no theorem connects the two.
- `Z`'s `0` has no single place among traction's values: under `⊗` and `⊚` it is traction's `ω`
  (`gauss_zero`), under `*` it is traction's `0`, which has no inverse. `ln 0 = −ω` (`lnZero`) is tied to
  `Bases`'s zero scale unit `−1 : 0` in prose only.
- `E` in `T/ZeroAlgebra.lean` is not yet stated on `Residual`'s coefficients, and still takes `log₀ 0 = 1`,
  an `ω/ω`. Its log is the real one, so a negative coefficient carries no half turn: `E(−1, 0) = E(1, 0)`.
- `T/RootAlgebra.lean`'s `X` has integer radicands, so `√` of a ratio is not stated, and `X` is not given
  `Residual`'s unreduced coefficient. `√0` as `Z`'s `0^½` is stated against `X`'s `√0`
  (`sqrtZero_as_zeroPow`), but no map from `X` to `Z` is given.
  The `√n` reading of a row is shown faithful for no `n`: that it is for every non-square `n` is not stated.
