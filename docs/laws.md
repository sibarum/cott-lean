# Laws, hardware and the literature

Part of the [cott-lean documentation](../README.md#documentation).

The mediant on integer registers, traction beside the division-by-zero literature, the model's own laws
stated exactly, and the law atlas.

## The mediant on integer hardware

**Registers keep `⊕`** (`T/Registers.lean`). A `w`-bit register is the ring `BitVec w`, and wrapping both
coordinates respects `⊕`, `+`, `*` and `⊗` (`wrapPair_oplus` and the rest). Reduction modulo `2^w` is a
quotient that `⊕` survives, unlike every quotient of `T/Quotient.lean`: it identifies pairs whose
difference is divisible, not pairs that are multiples of each other (`wrapPair_eq_iff`). The scatter
that sums these pairs on a GPU, and why every schedule of it gives one grid, is proved in
[vexelray-lean-proofs](https://github.com/sibarum/vexelray-lean-proofs).

## Next to the division-by-zero literature

`T(p,q) ↦ p/q`, with every `T(p,0)` going to the error element, maps T onto the rational common meadow
(`T/CommonMeadow.lean`). It respects `+`, `*` and `-` exactly, and the reciprocal everywhere but at the
quarter turns, and no map onto the common meadow respects all four (`no_surjective_hom_Qa`). Bergstra and
Ponse's fracpairs are T with the reciprocal multiplied by the denominator (`T/Fracpair.lean`,
`finv_eq_scale`). Every law of the model that differs from its written form differs by one added residue
`T(0,k)`, where `x + T(0,k)` is `x` with both coordinates multiplied by `k` (`T/Residue.lean`,
`plus_residue`).

## The model's laws, stated exactly

These are the model's laws, with the exact coordinate result wherever it differs from the law as written.

| law | result | file |
|---|---|---|
| `(x ⊕ y) ⊗ z = (x ⊗ z) ⊕ (y ⊗ z)` | exact | `Gaussian` |
| `(x + y) * z = (x * z) + (y * z)` | the right side is the left with both coordinates multiplied by `z.q`, which is the wheel's distributive law (`distrib_scaled`) | `Fraction` |
| `(T^m)^n = T^(m·n)` | exact, both signs | `Powers` |
| `T^(m+n) = T^m ⊗ T^n` | exact for same-sign exponents; otherwise off by `(p²+q²)^min(\|m\|,\|n\|)`, one norm per cancelled turn (`otimesPower_add`) | `Powers` |
| each operation against its inverse | `⊕` lands on `0ω` exactly; `⊗`, `+` and `*` land on `T(0, p²+q²)`, `T(0, q²)` and `T(pq, pq)`; `⊚` on `T(0, q²−p²)` | `Gaussian`, `Fraction`, `Velocity` |
| `z(T) = T(2ab, b²−a²)`, "a unit vector" | `z(T) = T²`, with norm `(a²+b²)²`, so `z(T)/(a²+b²)` is the unit vector (`doubleAngle_norm`) | `Powers` |

## The law atlas

`T/Atlas.lean`. Pair any addition `A` with any multiplication `M` among `⊕`, `+`, `*`, `⊗`, `⊚` and `∥`,
each with its own unit and inverse, and grade sixteen laws. The grades are `exact`, `ray` (a positive
multiple), `ratio` (a non-zero multiple), `par` (`det = 0`) and `fails`, and each cell has two: one over
all pairs, and one over generic pairs, off the axes and the light lines. `atlas` proves that every cell
of the 36 × 16 table is the strongest grade at which its law holds. The law holds there for every input,
and one of five fixed inputs fails every stronger grade (`witnesses_fail`, checked by `decide`).

- Eleven laws are exact in every pairing: both commutative, associative and unit laws, `-(x+y)`,
  `1/(xy)`, `--x`, `//x` and `(x/y)(z/w) = (xz)/(yw)` (`op_comm`, …, `op_frac`).
- Only `⊕` has an exact inverse. For each other operation, `x ∘ x⁻¹` is the unit scaled by `q²`, `pq`,
  `p² + q²`, `q² − p²` or `p²` (`inv_eq_scale`).
- Distributivity is exact exactly when `A` is `⊕` and `M` is not. It is off by a scale for `(+, *)` and
  `(∥, *)`, and fails for the other 29 pairings.
- `0·x = 0` is exact for `⊕` with every product but itself, off by a scale in nine pairings, and fails in
  the rest. `(−x)·y = −(x·y)` is exact in ten pairings and fails in the rest.

Every grade short of `fails` that is not exact comes from one side being the other scaled by a
polynomial `k`. Scaling by any `k` keeps `par`, by `k ≠ 0` keeps `ratio`, and by `k > 0` keeps `ray`
(`holds_par_scale`, `holds_ratio_scale`, `holds_ray_scale`). `scripts/LawAtlas.lean` reruns the grid
search and checks it against the proved `table` cell by cell.
