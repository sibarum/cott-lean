# OrientationAlgebras

An experiment beside `CottLean`. See [Experiments](../docs/experiments.md) for how experiments are laid
out.

## Question

Which algebras on four integers turn three-dimensional space, reach every orientation, and have no
singularity anywhere: no gimbal lock, no excluded angle, no element that collapses a direction? Hamilton's
quaternions are the known answer. This experiment looks for the others, including exotic ones, and asks
what each one makes exact that the others do not.

It starts from a result elsewhere in this repository: commuting algebras give non-commuting operations
once their conjugations are counted. Composing tessarine operations gives the Clifford relation
(`AlgebraicPhysics/Clifford.lean`), and the bicomplex product twisted by the conjugation is the integer
quaternions (`CottLean/Nested/CliffordPairs.lean`, `CC.twistEquiv_twist`).

## Status

Last change 2026-12-18. Everything below is proved in `Twisted.lean`, `Exact.lean`, `Orders.lean` and `Icosians.lean`.

### The family

The twisted pairs `w + x·i + y·j + z·k` with `i² = a`, `j² = b`, `k = i·j = −j·i`, for integer `a`, `b`. Each one
is a pair over the commuting ring `ℤ[√a]`, multiplied with `j·u = conj u · j`. Hamilton is `(−1, −1)`.

* The product is associative, the conjugate reverses it, and `q·q̄ = q̄·q = N(q)` with
  `N = w² − a·x² − b·y² + a·b·z²`, multiplicative for every `(a, b)` (`mul_assoc'`, `star_mul`, `mul_star`,
  `star_mul_self`, `nrm_mul`).

### Turning space, with the scale kept

* The turn `q·v·q̄` keeps vectors vectors (`turn_w`) and multiplies their norm by `N(q)²` (`nrm_turn`).
  Nothing is divided: the scale `N(q)` stays beside the turn.
* Turns compose as the product does, `turn (p·q) = turn p ∘ turn q` (`turn_mul`), and the order matters
  (`hamilton_order`, `eisenstein_order`).
* Turning back by `q̄` gives `N(q)²` times the original (`turn_star_turn`). Where `N(q) ≠ 0` the turn loses
  nothing (`turn_injective`).

### Where the singularities are

* **Definite members have none.** If `a < 0` and `b < 0`, only `0` has norm `0` (`definite_nrm_eq_zero`). So
  every nonzero quadruple is a turn that loses nothing (`definite_turn_injective`).
* **An indefinite member has them.** In the split quaternions `(−1, 1)`, `1 + j` has norm `0` (`split_null`) and
  its turn sends `j` to `0` (`split_collapse`). Its elements are Lorentz maps of 2+1, and the null cone is where
  the chart collapses.

So in this family, "charts orientation without singularities" is a condition on the algebra itself: the norm
form must be definite.

### Exact turns

* Hamilton: `1 + k` is a quarter turn, `(1 + k)⁴ = −4` (`hamilton_quarter`).
* Eisenstein, `(−3, −1)`: `3 + i` is a sixth of a turn about `i`, `(3 + i)⁶ = −1728` (`eisenstein_sixth`). It
  carries `j` to `6·j + 6·k` with scale `12` (`eisenstein_turn_j`). Since `k` has norm `3` here, that is
  `cos 60°·j + sin 60°·k/√3`.

### Comparing exact turns (`Exact.lean`)

* **The angle without dividing.** The vector part of `q` is the axis of its turn (`turn_axis`). The trace of
  the turn is `N + 2c`, with `c = w² − V` and `V` the norm of the vector part (`trace_eq`). So `cos θ = c/N`,
  and the pair `(c, N)` is kept. Every turn therefore has a rational cosine. By Niven's theorem (established,
  not formalized) the only finite orders that can be exact are 1, 2, 3, 4 and 6. Each one is a condition on
  integers: a half turn is `c = −N`, a third `2c = −N`, a quarter `c = 0` and a sixth `2c = N`.
* **Exact finite turns about the coordinate axes:**

  | axis | Hamilton `(−1, −1)` | Eisenstein `(−3, −1)` |
  |---|---|---|
  | `i` | 2, 4 | 2, 3, 6 |
  | `j` | 2, 4 | 2, 4 |
  | `k` | 2, 4 | 2, 3, 6 |

  Hamilton has a quarter turn on every axis (`hamilton_quarter_i`, `_j`, `_k`) and no third or sixth on any
  (`hamilton_no_third_i` … `hamilton_no_sixth_k`). Its thirds and sixths lie on the diagonal `(1, 1, 1)`:
  `1 + i + j + k` and `3 + i + j + k` (`hamilton_diagonal`). That is the frame of a cube. The Eisenstein
  member has thirds `1 + i`, `1 + k` and sixths `3 + i`, `3 + k` (`eisenstein_third_i` … `eisenstein_sixth_k`),
  and no quarter about `i` or `k` (`eisenstein_no_quarter_i`, `_k`). About `j` it behaves as Hamilton does
  (`eisenstein_j_like_hamilton`). That is a hexagonal frame with one square axis.
* Every "no" comes down to `w² = 3t²`, which has only the solution `t = 0` because `√3` is irrational
  (`sq_eq_three_mul_sq`).

### The maximal orders and their units (`Orders.lean`)

Each algebra has a larger ring of integers, its maximal order, which allows certain halves. The **Hurwitz**
order allows `(w + x·i + y·j + z·k)/2` with all four of one parity. The **Eisenstein** order is `u + v·j`
with `u, v ∈ ℤ[ω]`, `ω = (1 + i)/2`, so `w ≡ x` and `y ≡ z` mod 2. That both are maximal is established, not
formalized. Elements are stored doubled, so nothing is divided.

| | Hurwitz | Eisenstein |
|---|---|---|
| units | 24 (`hurwitz_card`) | 12 (`eisenstein_card`) |
| of which with no halves | 8 (`hurwitz_whole`) | 4 (`eisenstein_whole`) |
| distinct turns | 12 (`hurwitz_turns`) | 6 (`eisenstein_turns`) |
| identity, halves, thirds | 1, 3, 8 (`hurwitz_kinds`) | 1, 3, 2 (`eisenstein_kinds`) |
| group of turns | tetrahedral `A₄` | dihedral `D₃` |

* The lists are complete (`hurwitz_complete`, `eisenstein_complete`) and closed under the product
  (`hurwitz_closed`, `eisenstein_closed`). Two units turn alike exactly when they are equal or opposite
  (`hurwitz_turn_iff`, `eisenstein_turn_iff`).
* The halves double Hamilton's units (8 to 24) and triple the Eisenstein member's (4 to 12).
* **Neither order has a unit that is a quarter or a sixth turn.** Hamilton's quarter `1 + k` and the Eisenstein
  sixth `3 + i` are exact, but only with scale 2 and 12. Units give at most thirds and halves. The square
  frame and the hexagonal frame of `Exact.lean` appear only once a scale is allowed.
* So Hurwitz wins on units: it turns space as a tetrahedron with no scale at all. The Eisenstein order turns
  it as a triangle with flips.

### The icosians (`Icosians.lean`)

Give Hamilton's algebra coordinates in `ℤ[φ]`, `φ² = φ + 1`, kept as integer pairs `p + q·φ`. The doubled
icosians are:

* 8 with one coordinate `±2`;
* 16 with every coordinate `±1`;
* 96 even permutations of `(0, ±1, ±(φ − 1), ±φ)`.

* 120 distinct units, all of norm 1 (`icosian_card`, `icosian_nodup`, `icosian_norm`). The 24 with integer
  coordinates are Hurwitz's (`icosian_hurwitz`).
* **They form a group.** Each conjugate is an icosian and is the inverse (`icosian_star`). The product of two
  icosians is an icosian (`icosian_closed`). The proof does not check all 14,400 products in the kernel, which
  would be slow. It multiplies the 120 by two generators, `½(1 + i + j + k)` and `½(φ + (φ − 1)i + j)`
  (`gen_mul`), and writes each icosian as a word in them (`word_table`). Associativity over `ℤ[φ]`
  (`GQuat.mul_assoc'`) then gives every product.
* Units come in opposite pairs that turn alike (`icosian_pairs`). The kinds are 1 identity, 15 half turns,
  20 thirds, 12 fifths and 12 two-fifths (`icosian_kinds`). That is the rotation group of the icosahedron,
  `A₅`, with 60 turns. It is the largest finite group of turns in 3D.
* **The fifths are what ℚ cannot make exact.** Their cosines are `cos 72° = (φ − 1)/2` and `cos 144° = −φ/2`.
  Both are irrational, so by Niven no rational algebra holds them. Over `ℤ[φ]` they are exact, kept as
  `c = 2φ − 2` and `c = −2φ` against `N = 4`.

| | Lipschitz `ℤ` | Hurwitz | Eisenstein | Icosians `ℤ[φ]` |
|---|---|---|---|---|
| units | 8 | 24 | 12 | 120 |
| turns | 4 | 12 | 6 | 60 |
| group | `V₄` | `A₄` | `D₃` | `A₅` |
| orders | 2 | 2, 3 | 2, 3 | 2, 3, 5 |

### Open

* **Are the definite members different, or Hamilton in other coordinates?** Over the reals every definite
  member is Hamilton's algebra. Over the rationals they are not: by their Hilbert symbols (established, not
  formalized), Hamilton's algebra is ramified at 2 and ∞, and `(−3, −1)` at 3 and ∞. The axis table shows what
  that does to the exact turns. Still open: a frame-free comparison (each member's whole set of axes for each
  order, not only the coordinate axes), and other members such as `(−1, −3)`, `(−2, −1)` and `(−1, −7)`.
* **The icosians: all their units, and their laws over `ℤ[φ]`.** `Icosians.lean` lists 120 units and
  proves they form a group. That they are *all* the units of the icosian ring is established, not proved.
  Associativity over `ℤ[φ]` is proved. The other laws of `Twisted.lean` (the norm, the turn) are not, nor that
  only `±1` turn nothing, which is what makes the 60 pairs 60 distinct turns.
* **Turns with a scale.** How many exact turns each maximal order has at each scale `N ≤ n`, and how evenly
  they cover the orientations.
* **Bigger unit groups need a bigger number field.** Over ℚ no definite quaternion algebra does better than
  Hurwitz's 24 units (established, not formalized). The octahedral group (48 units) needs `ℚ(√2)`. The
  icosahedral group (120 units, the icosians) needs `ℚ(√5)`, with coordinates in `ℤ[φ]`. The icosians are the
  next candidate. They are also where the golden ratio and the quasicrystal work meet orientation.
* **Beyond the family.** Other four-dimensional products: non-associative ones, ones built by composing
  tessarine operations with `conjI` and `conjJ`, and ones where the turn is not a sandwich.
* **The comparison with classical charts.** Euler angles and the Rodrigues vector `v/w` are quotients of
  these pairs. The open task is to prove that each quotient adds its singularity: gimbal lock, and `w = 0`.
* **Count and density.** How many turns of each member have scale `N ≤ n`, and how evenly they cover the
  orientations.

## From CottLean

Nothing is imported yet. The experiment follows the specification's choice to keep pairs unquotiented: the
inverse is the conjugate and the scale `N(q)` is kept. The link to `CottLean`'s bicomplex twist
(`CC.twistEquiv_twist`) is stated in prose only.

## Files

| file | what it proves |
|---|---|
| `Twisted.lean` | the twisted pairs `(a, b)`: associativity, the norm and its multiplicativity, the turn `q·v·q̄` with its scale, its composition and undo; no singular element when `a, b < 0`; the split member's collapse; non-commuting turns; exact quarter and sixth turns |
| `Exact.lean` | the turn's axis and its cosine `c/N` from the trace; half, third, quarter and sixth turns as integer conditions; which of them each coordinate axis holds in Hamilton's integers and in the Eisenstein member; Hamilton's thirds and sixths on the diagonal |
| `Orders.lean` | the Hurwitz and Eisenstein maximal orders, doubled: their units listed, complete and closed under the product; when two units turn alike; 12 turns forming the tetrahedral group against 6 forming `D₃` |
| `Icosians.lean` | `ℤ[φ]` as integer pairs; Hamilton's algebra over it; the 120 icosians, doubled, a group, closed under the product by two generators and associativity over `ℤ[φ]`; Hurwitz's 24 among them; opposite pairs; 1, 15, 20, 12 and 12 pairs of units of each kind, the icosahedral group |

## Building

`lake build OrientationAlgebras`.
