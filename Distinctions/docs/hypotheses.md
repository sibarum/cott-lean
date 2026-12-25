# Hypotheses: a ledger of expressions, and orientation as a relation

2026-12-22. Working notes for later testing, not results. What is already proved is in the [README](../README.md) and
in [Arithmetic from one pair](arithmetic-from-one-pair.md).

Labels:

- **Established**: standard mathematics or physics.
- **By hand**: worked out in conversation, not yet in Lean.
- **Proved (Lean)**: checked here, with the file named.
- **Hypothesis**: a conjecture or a design bet. Each has a test, and what would count against it.

## The aim

One virtual graph of mathematics, with parts generated on demand, where operations and comparisons are done by walking
the graph and evaluating lazily. It has two layers:

- **The ledger.** Every expression gets an entry, kept as written. Nothing is simplified, nothing is approximated, and no
  entry is labelled "this is `i`".
- **Measurement.** Choosing a side, or reading off digits. Any technique will do here. Digits never return to the ledger.

As in COTT, `x - x` is kept as `0·x`. Ordinary arithmetic, where it is `0`, is one reading of it.

## H1. A plain ledger is general enough

An entry is an expression, a fact with its reasons, or a measurement. Entries may refer to themselves. Laws, such as
cancelling, belong to a reading and not to the ledger, so a contradiction reaches only the facts that relied on it.

- **Status:** the second half is proved (Lean, 2026-12-25, `Ledger.lean`): an answer depends only on the entries it rests on
  (`possible_local`), so a contradiction does not spread (`contradiction_stays`). That no expression needs a new kind of entry is
  still a hypothesis.
- **Test:** put `x = x + 1` in the ledger beside unrelated arithmetic. Every unrelated answer must be unchanged.
- **Against it:** a contradiction that spreads, or an expression that needs a new kind of entry.

## H2. New numbers are kept paradoxes

A unit appears when an entry has no solution in one reading and is kept anyway.

| entry | ordinary numbers | another reading |
|---|---|---|
| `x = -1/x` | nothing fits | `i` or `-i` |
| `x = 1 + 1/x` | the golden ratio or its partner | |
| `x = 1 - x` | `1/2` | nothing fits in true/false logic |
| `x = x + 1` | nothing fits | possible with an infinity |

Two cases should be kept apart. `i` is **forced**: no ordinary number fits. The nilpotent, the idempotent and `j` are
**chosen**: `{0, 0}`, `{0, 1}` and `{1, -1}` already fit, and something new appears only if one insists on it.

- **Proved** (Lean, 2026-12-25, `Opened.lean`): an opened pair can always be kept, whatever else is in the book (`opened_fits`, `all_fits`), and is forced
  to be new exactly when `s² - 4p` is not a square (`sides_iff`). `x = x + 1` and `1/0` cannot be kept in any ring (`never_repaired`), so not
  every paradox gives a number.
- **Status:** the table is by hand. That every unit of interest arises this way is a hypothesis.
- **Test:** give the engine only sums and products. It must find `x * x = -1` for the first entry with no rule that
  names `i`.
- **Against it:** a wanted unit that needs a rule of its own.

## H3. One null pair holds every opened pair

Take `a * a = 0`, `b * b = 0` and `a * b + b * a = 1`. Then `m = b * a * s - p * a + b` has sum `s` and product `p` with
`s - m`, for all whole `s` and `p`.

| wanted | in the null pair |
|---|---|
| nilpotent | `a` |
| idempotent | `a * b` |
| squares to `1` | `a * b - b * a` |
| squares to `-1` | `b - a` |
| golden ratio, `G * G = G + 1` | `a + b + a * b` |

- **Status:** proved (Lean), in any ring with such a pair (`NullPair.lean`: `opens`, `independent`). The pair itself is
  `fermion_iff` in `Couplings.lean`.
- **Caution:** this is expected, since the pair generates the two by two matrices. It is a convenience and not evidence
  that the pair is special.
- **Caution:** it depends on the closing being `1`. The integer form of Cl(4,1)'s own null pair has a different scale,
  and its only idempotents are `0` and `1` (`AlgebraicPhysics/ConformalCatalogue.lean`). So the match with tessarines
  and Cl(4,1) needs halves.

## H4. A value is what has not been ruled out

Nothing ruled out is bottom, which is `0/0`. One possibility left is an ordinary value. None left is a contradiction.
Computing only rules things out.

The possibilities belong to the graph as a whole, not to each entry. If `x` is `{√2, -√2}` and each entry kept its own
list, `x - x` could read as `2√2`. It must read as `0`, because both come from one branch.

- **Status:** hypothesis. That computing only rules things out is proved (Lean, 2026-12-25, `grows_rules_out` in `Ledger.lean`). Close
  to domain theory and propagator networks (established). The test below is proved (Lean, 2026-12-25), its last part in
  `Measured.lean` (`six_told`, `measured_apart`).
- **Test:** `x - x` reads as `0`. `0/0` stays at nothing ruled out. `√2 * √3` against a separately opened `√6` answers
  "equal or opposite", and measuring either sign leaves the rest consistent.
- **Against it:** keeping the links costs so much that small examples are out of reach.
- **Limit found** (2026-12-22): with two coupled systems this can fail for a whole graph (H7, the magic square). Every step
  has possible values and every loop has possible choices, yet no choice covers all of them, and nothing is wrong with the
  graph. So "nothing fits" must not be read as "contradiction" there. Possibilities belong to a loop of steps that commute,
  and not always to the whole.

## H5. Size is absolute, orientation is a relation

Multiplying a value by its mirror image, the same value with the pair's sides exchanged, gives its **size**, an exact
number that does not depend on which side is which (`Opening.size` in `Openings.lean`). What remains is
**orientation**, and it exists only between two entries. So the ledger records "`#8` is opposite to `#7`", never "`#7`
points up".

- **Status:** the size formula is proved (Lean), and so is the test below, for every book (2026-12-25, `swap_same` in `Ledger.lean`).
  Measuring is what tells the sides apart (`root_told` in `Measured.lean`). The rest is a hypothesis.
- **Test:** exchange the two sides of any opened pair everywhere. No answer may change before a measurement. This can be
  run on random graphs, and it also detects units that were hardcoded.
- **Known gaps:** with `j`, idempotents and nilpotents, a value that is not zero can have size `0`, and then there is
  no such split. The size is not distance from zero either: the golden ratio and its partner share the size `-1`.
  Distance belongs to measurement.

## H6. The relation is exact, and scores are computed from it

One value times the mirror image of another is `c + s·(unit)`, their relative orientation before scaling.

| kind of pair | `c` acts like | `s` acts like | `s / c` |
|---|---|---|---|
| `i` | cos | sin | tan |
| `j` | cosh | sinh | tanh |
| nilpotent | `1` | the shift | the shift |

The kind of pair decides which scores there are. An `i` pair has `cos²` and tan, and a `j` pair has `cosh²` and tanh. So
`cos²` and tanh never score the same relation. None of the four is the relation itself, which is `c` and `s` together.

All four are exact fractions when the values are built from whole numbers and the sizes are not `0`, while cos and cosh
usually need a square root. For `1 + i` against `1`,
`cos²` is `1/2` and tan is `1`. For `5 + 3j` against `1`, tanh is `3/5`.

Scores lose information. `cos²` forgets left from right and same from opposite, so the `cos²` from A to B and from B to
C do not give the one from A to C. The relation itself does.

- **Status:** the table is established for unit values. "Store the relation, compute the score" is a design bet.
- **Test:** chain relations round random graphs, and check every score against one computed directly.
- **Not claimed:** that `cos²` is a probability. The [rotor work](../../CliffordMachine/docs/rotors-and-bell.md) uses it
  as one. Nothing in this graph produces chance.

## H7. A twist can belong to a loop

Follow orientation facts round a loop of entries. If they come back unchanged, all is consistent. If not, it is either
a contradiction or a twist that belongs to the loop and to no single entry.

- **Status:** the twist is proved for known cases (`Spiral.lean`), and the ledger finds it from links alone (`Loops` in
  `cott-ledger`), both 2026-12-22. Whether there is one that is not already known is open.
  - *Produced, not given:* take four plain values round zero and link each root to the nearer root of its neighbour. No
    choice of roots meets every link (`roots_twist`), though a choice exists with one left out (`roots_but_one`) or on a
    loop that misses zero (`roots_settle`). Only values and order went in.
  - *The same for full turns:* no labels on the nodes count them all the way round (`ring_no_count`).
  - This is known mathematics (winding numbers, and the two sheets of the square root). It is a check with a known
    answer, and not a new result. In physics, gauge fields work this way (established).
- **Test:** give the ledger the same two loops with links stored first. It should report one turn round zero and none
  beside it. *Passed*, with no values on the nodes. On random loops it agrees with counting quadrants and with trying every
  choice of square roots.
- **What the test showed:** with one pair that commutes, the twist can only be the winding round zero. If the directions
  agree round every loop, the nodes can be given values one after another from any start, so links say no more than values
  and the short way between them.
- **In general** (Lean, 2026-12-25, `Links.lean` and `Turns.lean`): places that meet every link exist exactly when the loops allow it, for any
  steps and any reading, and signs count the turns of any loop. So the ledger's way of reading links is right, and not only on random loops.
- **Where order matters** (`Squares.lean`, and `CoupledLoops` in the ledger, 2026-12-22): two coupled pairs have a twist
  that one pair cannot. In the square `a`, `b`, back `a`, back `b` of half turns, neither half turn has a short way, so
  which way it goes is open. The loop is twisted whichever way they go. With one pair the same square always cancels.
  - The twist needs opposite links to be *the same* step. With four unrelated half turns nothing is settled. So what
    carries it is a relation between links, which no value on a node records.
  - Once round is a twist and twice round comes undone, by a chain of loops in the ledger that all fit.
  - All of this is known: it is how rotations in space lie under the unit quaternions, and is where spin one half comes
    from.
  - **The magic square** (`MagicSquare.lean`, and `Together` in the ledger, 2026-12-22). Two coupled systems side by side
    have nine steps in six loops. The steps of each loop commute. Every loop can be given values, any five can, and all six
    cannot. The ledger finds this and names the loops that clash. This is the square of Mermin and Peres, and is known.
    - What was asked had to be made stricter first. That no choice of *ways* fits several loops is not special, since three
      half turns about one axis already do it. That no choice of *values* fits is, because one pair always has values.
    - It needs two systems. In one, steps that commute rest on one pair, so there are always values.
- **Notation:** a direction and a step are unreduced pairs, and whole turns are counted round the loop. `π` and angles
  belong to measurement only.
- **Caution:** when orientations are computed from values, every loop closes and there is no twist. In the square root
  the values do close. What twists is the choice of root, which the values leave open.

## H8. Comparison ends, if equality has a chosen precision

"COTT-algebraic" means the closure of the operations starting from the integers, logarithms included. There are three
kinds of equality:

| equal as | how it is decided |
|---|---|
| written form | always, by comparing expressions |
| proven by relations | exactly, when a path is found |
| measured value | to a chosen precision |

If two real values differ, narrowing proves `<` or `>` in finite time. If they do not, it reports "the same to this
precision". That is not equality, since it does not chain, so entries are never merged because of it.

- **Status:** for real values that can be narrowed, by hand. Exact equality is always decidable for algebraic numbers
  (established). With powers and logarithms together, no method is proved to work always; one exists if Schanuel's
  conjecture holds (established).
- **Test:** settle `√10 > √2 + √3` exactly. The product of the mirror images of `√10 - √2 - √3` is `1`, so the
  difference is at least `1/6.31³`, and a rough calculation finishes it.
- **Known gap:** dividing by something that is secretly zero never narrows. The answer there is "not settled".

## H9. Order without decimals

- Powers of counting numbers are ordered by counting: `√5 < 2^(7/6)`, because sixth powers give `125` and `128`.
- Among the real numbers, `a ≤ b` exactly when `a + y * y = b` can be completed. So order is whether a graph has a
  solution. It disappears once `i` is allowed.

- **Status:** proved (Lean), on the graphs of `Logs.lean` and `Wires.lean` (`Order.lean`: `lt_iff_count`,
  `sqrt_five_lt`, `atMost_real`, `atMost_complex`).

## H10. The linking rule needs only one step

Take nodes with moves that can be undone, and induction from any starting node in both directions. On the integers,
asking only that `a * (b + 1) = a * b + a`, with `a * 1 = a`, gives the whole rule
`a * (b + c) = a * b + a * c`.

- **Status:** proved (Lean), in `Steps.lean`. It holds on any carrier whose steps reach everything (`linked_of_steps`),
  and the integers are one case (`int_linked_of_step`). A step of `1` does not reach the fractions, and there it is not
  enough (`rat_step_not_enough`).
- **Still open:** whether the one step can itself be derived.

## H11. Undecided signs may cancel

A square root leaves two signs. If those signs could serve as weights, two routes through a graph might cancel, which
is what separates quantum behaviour from ordinary missing information.

- **Status:** hypothesis, and a long shot.
- **Test:** find a graph where two allowed routes cancel, with the weights coming from the graph.
- **Against it:** every such graph needs its weights added by hand.
- **Not the same as the magic square** (H7). There values cannot all exist together, which already separates it from missing
  information. But no routes cancel in it and no weights appear, so this is still open.

## H12. One graph, other operation pairs

Keep the graph and change what its `+` and `*` nodes do, using any pair where the second distributes over the first.
What stays the same belongs to the graph. What changes belongs to the reading.

| `+` node | `*` node | void | unit | `n` rounds of `1` | compared with ordinary arithmetic |
|---|---|---|---|---|---|
| power sum `(xᵏ + yᵏ)^(1/k)`, `k ≠ 0` | `*` | `0`, or `∞` if `k < 0` | `1` | `n^(1/k)` | the same on positive reals, through `x ↦ xᵏ` |
| parallel sum `x ∥ y`, which is `k = -1` | `*` | `∞` | `1` | `1/n` | the same, through `x ↦ 1/x` |
| `max`, or `min` (the limits `k → ±∞`) | `*` | `0`, or `∞` | `1` | `1` | different: `x + x = x`, and nothing completes to void |
| geometric mean `√(x·y)` | `*` | none | `1` | none | different: no void, and grouping matters |
| `*` | `g^(log x · log y)`, logs to base `g` | `1` | `g` | `1`; from `g` it is `gⁿ` | the same, through `x ↦ gˣ` |
| `log(gˣ + gʸ)`, to base `g` | `+` | `-∞` | `0` | `1 + log n`; from `0` it is `log n` | the same, through `x ↦ log x` |
| mediant `⊕` on integer pairs | each quadratic ring's product | `0ω` | one per product | `n` times the unit, from the unit | different: one `+`, many products |
| fraction `+`, or `∥`, on unquotiented pairs | `*` | `0/1`, or `1/0` | `1/1` | `n/1`, or `1/n` | distributes only up to a scale |

The power sums, the parallel sum and the products over `⊕` are in CottLean ([rings](../../docs/rings.md),
`T/PowerSum.lean`, `T/Parallel.lean`). No geometric sum was found there. The table has two candidates for it: the
geometric mean, and the row where `*` itself takes the place of `+`.

- **Status:** experiments 1, 3 and 6 are proved (Lean), and 2, 4, 5 and 7 in part (`Pairs.lean`, `Mirror.lean`). 8 is
  open. The row with `log(gˣ + gʸ)` is by hand.
- **How:** `Nodes` says which values may meet at each node, for `+`, `*`, void and unit, and `Runs` is `Allows` for any
  nodes. Nodes are relations, so a sum may have several values, and void may be missing.

Experiments, in order:

1. **Carrying across.** Prove once that if a one-to-one map carries one pair of operations to another, every graph
   allows the matching values. This settles all the "the same" rows together.
   *Against it:* a graph that tells two such rows apart, which would mean something ordinary was hardcoded.
   **Proved** (`runs_carry`). If the map is not one-to-one, only one direction holds (`runs_push`).
2. **What the numbers become.** Run `count`, `fraction` and the logarithm rows on the power sums. Expected: the count
   `n` reads as `n^(1/k)`, so the same graph gives `√n` at `k = 2`. If fractions are the measuring stick, `k` decides
   which counts are fractions, although the graphs do not change.
   **Proved** for counts and fractions, at every `k` but `0` (`power_count`, `power_fraction`). The logarithm rows are not
   done. *Found on the way:* for a negative `k`, void is `∞` and still absorbs, so `0 * ∞` has to be `∞`
   (`parallel_zero_top`).
3. **Completing and the foundation.** At `k = 2`, completing `{1, ?}` to void asks for `y² = -1`, so the negative of `1`
   is `i` or `-i`, and the pair has to be opened. For any whole `k ≥ 1`, sides that cancel both ways satisfy `aᵏ = ±i`.
   At `k = 2` that is an eighth root of `1`. The power sum then has several values, so state it as the
   relation `zᵏ = xᵏ + yᵏ`, as `T/PowerSum.lean` does. *Question:* is `k` then a choice of which root the foundation is?
   **Proved** (`completes_two`, `power_sides`, `power_sides_two`): the sides are exactly those with `aᵏ = ±i`, so `k` does
   choose the root. *The price:* adding void no longer leaves a value alone. For squares it forgets the sign
   (`void_forgets`).
4. **The base is the unit.** In the row where `*` replaces `+`, the unit is `g`, the logarithm's base. So "one graph run
   with either operation" (`Logs.lean`) may be one step on a ladder of pairs, each `*` becoming the next `+`. Test
   whether `LogRow` follows from experiment 1, and whether the ladder can be climbed without choosing `g` from outside.
   This also bears on the hyperoperations listed in [not covered](../../docs/not-covered.md).
   **Proved** for one step: the rows are one graph run in two pairs, each from its own unit (`logRow_iff_units`). The
   ladder cannot be climbed on void and unit alone, since the next unit is never either of them (`base_new`). A count,
   such as `2`, is still possible, as in `Trunk.lean`.
5. **Where the graph notices.** Run the same graphs on `max` and on the geometric mean, and list which theorems of
   `Wires.lean`, `Logs.lean` and `Core.lean` fail. Expected on `max`: the linking rule holds, every count from one up is
   the same, and the exponents can no longer be told apart. This shows which results need more than distributivity.
   **Proved** as expected (`greater_linked`, `greater_count`, `greater_fraction`). The geometric mean is linked too, but
   nothing can be its void, and grouping matters (`geometric_linked`, `geometric_no_void`, `geometric_grouping`). What sets
   both apart is `x + x = x`, which no ring has (`idempotent_not_ring`). The full list of failing theorems is not made.
6. **Two sums in one graph.** Allow `+` and `∥` together. On positive values `(x + y) * (x ∥ y) = x * y`, and the same
   holds for the power sums at `k` and `-k`, and for `max` with `min`. So `*` may be derivable from a sum and its mirror.
   From `1` alone, `+` and `∥` reach every positive fraction, with no completing. *Question:* how far does a sum with
   its mirror settle `*`? The aim is how the operations are tied, not to remove `*`, which stays fundamental.
   **Proved on positive values, given unit.** `product` is a graph of `+`, `∥`, branch and unit, with
   no `*` node, that allows `x`, `y`, `z` exactly when `x * y = z` (`mirrored_product`). Without unit no graph does, however
   large (`unitless_no_product`). Every positive fraction is reached by joining to `1` alone (`grown_iff`).
   **Proved with void and negatives too**, in every commutative ring where doubling loses nothing (`mirroredAll_product`),
   by a shorter graph: `x * x` is `x` less `x ∥ (1 - x)`. It asks for the mirror only at two values whose sum is `1`, so
   `x ∥ -x` and `0 ∥ 0` never arise, and how they are read makes no difference (`product_of_unit_sums`). At those values the
   mirror sum *is* the product, since `(x + y) * (x ∥ y) = x * y`.
   *What it relies on:* unit (`unitlessAll_no_product`), a mirror at all (`sumOnly_no_square`), and the right one. Taken
   through `-x` instead of `1/x`, the same graph gives one half whatever goes in (`negMirrored_product`).
   *Reading:* `+` cannot do without a second operation. The reciprocal is what completes a pair to unit by `*`, so `*` is
   still present inside the mirror.
7. **One `+`, many products.** On pairs with `⊕`, every product passes the linking rule, so find the smallest graph that
   separates them. Expected: `x * x = -1` has a solution only at discriminant `-4`, the Gaussian integers.
   **Proved** for that one equation (`quadratic_neg_one`). It picks out the Gaussian integers and does not separate the
   others from each other.
8. **Unquotiented pairs.** Here `z * (x + y)` and `z * x + z * y` differ by the scale `z.q`, and by `z.p` for `∥`. In
   experiment 6 the extra scale is the numerator of `x + y`. Test whether the ledger can keep that scale as an entry, so
   that the linking rule holds exactly with its residue, and what a loop of such scales does (H7).
   **Half answered** by `Residue.lean` (2026-12-23): the scale is a residue, and it is kept exactly. The linking rule with its
   residue, and loops of such scales, are not started. The first ledger (`cott-ledger`) reads what cancels by `+` since 2026-12-25 (`Residues`), but not yet what cancels by `*`, and this needs
   that reading.
9. **`*` and `^` in the same graph.** The pair itself is the thing to abstract: values that join, and numbers that act on
   them, linked by acting on a whole being acting on its parts. Then put `*` and `^` where `+` and `*` were.
   **Proved** (`Powers.lean`):
   - *The pair.* `OpPair` holds for `+` with `*` and for `*` with `^`. Acting by a count is that many rounds of joining
     (`act_count`). Choosing a base matches numbers with values, and then any such pair is ordinary arithmetic
     (`base_carries`). This is a module in algebra, written without favouring `+`.
   - *`^` has an order.* The linking rule holds with the exponent on the shared line and fails with it on the other
     (`powers_linked`, `powersBack_not_linked`). Rounds are towers in the first order and always `1` in the second.
   - *No fractions.* Rounds of `^` joined end to end do not multiply: two and two is `256`, four is `65536`
     (`tower_not_seq`). For `+` and `*` they do, which is what lets rounds be read as fractions.
   - *No numbers of its own.* Counted from unit, everything is `1` (`powers_no_numbers`). The exponents come from the
     pair below.
   - *The foundation gets an order.* With void and unit both `1`, positive values have no sides but `1` and `1`. The
     complex numbers have two different sides with `a * b = 1` and `a ^ b = 1` (`powers_sides`), near `0.152 + 0.213i` and
     its reciprocal. They never cancel in both orders (`powers_sides_ordered`).
10. **Void and unit change places with the operations.** `1` is unit for `*`, and void once `*` is in the place of `+`
    (`one_changes_role`). So exchange them: void `1`, unit `0`.
    **Proved:** void and unit are different again, and rounds of `^` start one step earlier: `0`, `1`, `x`, `x ^ x`
    (`exchanged_tower`). But `0` is not neutral for `^`, and no two values are sides (`exchanged_no_sides`), since `0` has
    no reciprocal.
    *Not a way out:* `{0, ∞}` would be sides if `0 * ∞` were `1`, but an invertible `0` was tried before and fell apart.
    *Question:* the exchange may belong between two kinds of thing. The unit of the numbers acting becomes the void of the
    values joining. Should a foundation then have one side in each?
11. **The pair in the ledger** (`Counts` in `cott-ledger`). An entry can be a number acting on a value, and a question about
    values that join is moved one level down, to the numbers. The same code does `3x + 4x = 7x` and `2^3 * 2^4 = 2^7`, each as
    `3 + 4` of a base.
    **Proved** (Lean, 2026-12-25, `Counts.lean`), but for the bounds on logarithms the Java uses. With several bases, `*` needs only whole numbers that share no factor, found by common divisors.
    So equality of products of fractional powers is exact with nothing factored. Primes are what the bases come to if
    every number is in the question.
    *Open:* questions that need both levels at once, such as `2^√2 + 2^√2` against `2 * 2^√2` asked by `*`.

Caution: experiments 1, 2 and 4 were expected to succeed, since most of the pairs are ordinary arithmetic under another
name. Building `*` from sums and reciprocals in 6 is a known trick in algebra. What it adds here is that the graph needs
only the mirror and unit, and the mirror only where the sum is unit.

## First things to do

1. H3, H9 and H10 were small Lean proofs. *Done 2026-12-22.*
2. A first ledger tests H1, H2, H4, H5 and H8 together. *First version 2026-12-22*, in Java, in the sibling project
   `cott-ledger`. The five examples pass: `x - x`, `x = -1/x`, `x = x + 1`, `√10` against `√2 + √3`, and exchanging
   sides on random ledgers. That supports the five and settles none. Its reading is ordinary arithmetic, so the residual
   `0·x` is kept as written, and read since 2026-12-25 by a reading of its own (`Residues`). Logarithms were added later (H12, experiment
   11). Answers do not list what they relied on.
3. H7 and H11 are the ones that could show something new. Agree on what counts as failure before starting.
4. H12 is mostly done, 2026-12-22. Next in it: whether a foundation can have one side among the numbers
   and one among the values (10), and the unquotiented pairs (8), which need the ledger to read what cancels by `*`.
