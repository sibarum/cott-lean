# Distinctions

An experiment beside `CottLean`. See [Experiments](../docs/experiments.md) for how experiments are laid
out.

## Question

How much structure comes from drawing distinctions alone? The object is a graph of binary partitions with no
values on it. Values, and the names of the operations, belong to a perspective, and defining a perspective
collapses distinctions: different nodes may get the same value. Everything starts from one pair that cancels
whichever way it is read, `a + b = void` and `a * b = unit`. The experiment asks what that pair forces, and what
ordinary arithmetic adds to it.

## Status

Last change 2026-12-21. Everything under *Proved* is in the Lean files.

### The definitions (`Graph.lean`)

| informal | Lean |
|---|---|
| `partition(x) = {a, b}` | `Graph.part`: opened, way unknown |
| `split` and `polarize`, each the one the other is not | `Op`, `Op.other` |
| `{a, b} & {c, d} = x`, one node opened both ways | `Graph.link` |
| a perspective | a `Labelled` graph that is `Consistent` with a `Reading` |
| collapsing a perspective back to the bare graph | `Labelled.forget` |
| `+` undoes `split`, `*` undoes `polarize` | `Reading.join` |
| void and unit | `Reading.neutral` of each operation |

A `Reading` assumes that each operation is commutative and has a neutral value. It does **not** assume
associativity, distributivity, `a * void = void`, or any other link between the operations.

### Proved

* **The names are relative.** Exchanging `split` and `polarize` everywhere keeps the graph, every value and
  consistency (`forget_swap`, `value_swap`, `consistent_swap`). The foundation is unchanged by it too
  (`Foundation.swap`).
* **Pairs are unordered.** Mirroring every partition keeps consistency (`consistent_mirror`).
* **The four opening rules follow** (`Foundation.four_rules`): `split(void) = polarize(unit) = {a, b}` and
  `split(unit) = polarize(void) = {void, unit}`. The second pair needs only the neutral values.
* **`a` and `b` are neither void nor unit** (`Foundation.ne_neutral`). So in `polarize(1) = {-1, 1}` the `1` on
  the right cannot be the unit on the left.
* **The first distinction that can be seen.** Any `x` opens into itself and a neutral. That shows two different
  values unless `x` is that neutral (`neutralOpening_visible_iff`), and there the foundation supplies `{a, b}`.
* **Numbers count rounds.** Recursing `split` from void for `n` rounds leaves `n` copies of `a` and `n` of `b`,
  and the whole is still void (`rounds_consistent`, `rounds_count`).
* **`a * a = -1` does not follow.** On a four-value clock the foundation holds, both operations are associative,
  and `a * a` is void (`clock_foundation`, `clock_assoc`, `clock_not_square`, `clock_cross`).
* **What makes it follow.** Distributivity and an absorbing void are enough (`squareIsMinusUnit_of_distrib`), so
  it holds in every commutative ring (`ring_square`). In the Gaussian integers the pair is `{i, -i}`
  (`gaussian_foundation`): sum zero, product one.
* **The integers have no foundation pair** (`int_no_foundation`). `-1 + 1 = 0` is only its additive half there.
* **`~>` and `=>`.** For two different integers, the value of their node determines the operation
  (`int_op_determined`). `{-1, 1} & {0, 1} = 0` has exactly one consistent reading (`int_link`).

### Shared nodes (`Shared.lean`)

`Graph` is a tree: every node has one parent. `Net` lets two nodes open into the same pair, and lets a node lie
inside its own opening. A `Perspective` on it gives every node a value and every opening an operation, with
two openings of one node opposite. The foundation is then a graph, `foundationNet`: two nodes that share both
of their openings, `{a, b}` and `{void, unit}`. Proved:

* **Sharing a pair links two nodes.** If a perspective tells them apart, it reads their openings of that pair
  opposite ways (`Perspective.way_of_shared`).
* **Of three nodes sharing a pair, each perspective collapses two** (`Perspective.collapse_of_three`). This limits
  a perspective, not the graph: which two can differ from one perspective to the next.
* **The shape does not say which node is void**, nor which side is `a` (`foundationNet_symm`).
* **The shape forces the foundation**, if either operation can be undone (`foundation_of_shape`). A perspective
  that tells the two sharing nodes apart, and `a` from `b`, reads the two nodes as the two neutral values and
  `{a, b}` as a foundation pair. Conversely every foundation pair is such a perspective
  (`Foundation.perspective`).
* **In ordinary arithmetic the shape is looser**, because `0 * u = 0` for every `u`. Any `a` gives a perspective:
  void is `0`, the pair is `{a, -a}`, and unit is read as `-(a * a)` (`ringPerspective`). For `{2, -2}` all four
  values differ (`int_two_injective`). For `{-1, 1}`, unit collapses with `-1` (`int_one_collapses`).

### Judged by all perspectives together (`Meaningful.lean`)

A collapse is relative to the perspective that makes it. So a graph is `Meaningful` in a reading if every two of
its nodes are told apart by *some* perspective. Proved:

* **Any number of nodes can share one pair meaningfully**, given a foundation pair with void and unit different
  (`fan_meaningful`). For each node there is a perspective that singles it out.
* **With three or more, no single perspective shows the whole graph** (`fan_no_whole_view`). `three_share` has both
  at once on the clock.

### Found while formalizing

* **In a tree the foundation is a fact about a reading, not about the graph.** It speaks of `{a, b}` around void
  and around unit, which are two nodes, so a `Graph` holds two copies with equal labels. This is why `Net` was
  added.
* **A perspective need not collapse any two values.** `1 + 2 = 3` shows three (`int_no_collapse`). What a
  perspective always settles is which operation each partition has.

### Open

* Is undoing an operation (`Cancellative`) part of the algebra? `split` and `polarize` are openings, and the
  shape forces the foundation only if closing loses nothing. It excludes ordinary multiplication by `0`.
* Numbers as rounds of `split` are still stated on the tree. On a `Net` they should be walks round the loop.
* What carries over between two perspectives on one graph, beyond the graph and its links?
* Fractions. Recursing `split` gives counts. `1/n` as the partner of `n` under `polarize` is not derived.
* Whether distributivity can be stated as a collapse, by identifying copies of a node.
* Whether any graph has readings that cannot be merged into one, which is what a quantum-like version needs.

## From CottLean

Nothing is imported. It departs from the specification throughout: void and unit are only neutral values, void
is not assumed to absorb, and no law links the two operations.

## Files

| file | what it proves |
|---|---|
| `Graph.lean` | operations, readings, graphs and labelled graphs; the names of the operations are relative and pairs are unordered |
| `Foundation.lean` | the foundation pair; the four opening rules; `a`, `b` are not neutral; when an opening can be seen; numbers as rounds of `split` |
| `Models.lean` | the clock, where `a * a = -1` fails; ordinary arithmetic, where it holds; no foundation pair in the integers; when a value determines the operation |
| `Shared.lean` | graphs with shared nodes and perspectives on them; sharing a pair forces opposite readings; the foundation as a shape, what it forces when operations can be undone, and how ordinary arithmetic loosens it |
| `Meaningful.lean` | a graph judged by all its perspectives: any number of nodes can share a pair with every distinction seen from somewhere, though from three on no one perspective shows them all |

## Building

`lake build Distinctions`.
