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

- **Status:** hypothesis.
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

- **Status:** by hand. The table, and the formula for every `s` and `p` from -3 to 3, were also checked by computing with
  two by two matrices. The pair itself is `fermion_iff` in `Couplings.lean`.
- **Test:** prove it in Lean, in any ring with such a pair.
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

- **Status:** hypothesis. Close to domain theory and propagator networks (established).
- **Test:** `x - x` reads as `0`. `0/0` stays at nothing ruled out. `√2 * √3` against a separately opened `√6` answers
  "equal or opposite", and measuring either sign leaves the rest consistent.
- **Against it:** keeping the links costs so much that small examples are out of reach.

## H5. Size is absolute, orientation is a relation

Multiplying a value by its mirror image, the same value with the pair's sides exchanged, gives its **size**, an exact
number that does not depend on which side is which (`Opening.size` in `Openings.lean`). What remains is
**orientation**, and it exists only between two entries. So the ledger records "`#8` is opposite to `#7`", never "`#7`
points up".

- **Status:** the size formula is proved (Lean). The rest is a hypothesis.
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

- **Status:** hypothesis. In physics this is how gauge fields work (established).
- **Test:** build a loop whose facts multiply to something other than `1`, in a reading that has no contradiction.
- **Caution:** when orientations are computed from values, every loop closes and there is no twist. A twist is possible
  only if the relations come first. Whether the ledger ever *produces* one, rather than being given one, is the real
  question.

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

- **Status:** by hand.
- **Test:** prove both in Lean on the graphs of `Logs.lean` and `Wires.lean`.

## H10. The linking rule needs only one step

Take nodes with moves that can be undone, and induction from any starting node in both directions. On the integers,
asking only that `a * (b + 1) = a * b + a`, with `a * 1 = a`, should give the whole rule
`a * (b + c) = a * b + a * c`.

- **Status:** by hand.
- **Test:** prove it in Lean, and find which other carriers it holds for.
- **Against it:** nothing on the integers. The open part is whether the one step can itself be derived.

## H11. Undecided signs may cancel

A square root leaves two signs. If those signs could serve as weights, two routes through a graph might cancel, which
is what separates quantum behaviour from ordinary missing information.

- **Status:** hypothesis, and a long shot.
- **Test:** find a graph where two allowed routes cancel, with the weights coming from the graph.
- **Against it:** every such graph needs its weights added by hand.

## First things to do

1. H3, H9 and H10 are small Lean proofs.
2. A first ledger tests H1, H2, H4, H5 and H8 together, with the five examples: `x - x`, `x = -1/x`, `x = x + 1`,
   `√10` against `√2 + √3`, and exchanging sides.
3. H7 and H11 are the ones that could show something new. Agree on what counts as failure before starting.
