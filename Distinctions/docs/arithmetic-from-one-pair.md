# Arithmetic from one pair

*Counting numbers, fractions, roots and logarithms as different uses of the same few pieces.*

This is a different way of looking at familiar arithmetic, not new arithmetic. Everything it arrives at is already
known. What is fun is how few pieces it takes, and how often two ideas that are taught separately turn out to be one
idea used twice. The main results are checked in Lean, and the names in the last section point to the proofs.

## A pair with two closings

Start with two things, `a` and `b`, and no idea what they are. There are two ways to close them into one:

```
a + b = s        a * b = p
```

On its own the pair has no values. They appear when somebody says what it closes to. The simplest thing to say is that
the two sides cancel, both ways at once:

```
a + b = 0        a * b = 1
```

No two whole numbers do that. In the complex numbers exactly one pair does: `i` and `-i`. So the first thing asked of
the pair already needs a number that school saves for last. Nothing says which side is `i` and which is `-i`. The pair is
settled, and the labels are up to whoever is looking.

## Three moves

The relation has no inputs or outputs. It connects four places: two sides and two closings. What it does depends on
which places you already know. Start with only `0` and `1`:

| move | you know | you find | it takes you to |
|---|---|---|---|
| **close** | both sides | a closing | the counting numbers |
| **complete** by `+` | one side and the sum | the other side | the negatives |
| **complete** by `*` | one side and the product | the other side | the fractions |
| **open** | both closings | the two sides | everything arithmetic and square roots give, `i` included |

Each move is added to the ones above it, and the last column is exact: those numbers and no others. (For the last row,
the roots have to exist among the values one is working with.) Subtraction, division and square roots are not extra
operations here. They are `+` and `*` asked from a different place.

## Branch

To use a number twice, the graph needs a node that says so. A **branch** joins three lines and says they carry the same
value. That gives three kinds of node:

| node | what it says about its three lines |
|---|---|
| `+` | `a + b = c` |
| `*` | `a * b = c` |
| branch | `a = b = c` |

With `+` and branch alone, every counting number is a graph. Three is "branch into three, then add up". Joining two such
graphs end to end multiplies them. Since a graph has no direction, it can also be read backwards, and that is division:
`p / q` is the graph of `p` forward and then the graph of `q` backward.

Even the forbidden fractions are good graphs. `1/0` says "this end is `0`" and nothing about the other end. `0/0` says
nothing at all. Neither breaks anything.

## Same graph, other operation

Take the graph of a number and replace every `+` with `*`, and the starting value `0` with `1`. Nothing else
changes:

| graph | with `+` | with `*` |
|---|---|---|
| 2 | double | square |
| 3 | triple | cube |
| 1/2 | halve | square root |
| 0 | always `0` | always `1` |
| -1 | opposite | reciprocal |

So powers are not a third operation. They are what the counting numbers look like through `*`.

Hold both sides equal with a branch and close them. Closing to `0` by `+` leaves only `0`. Closing to `1` by `*`
leaves two answers, `1` and `-1`. That is where the two signs of a square root come from, and the graph does not choose
between them.

## The logarithm was there all along

Now run one graph both ways, starting from a single `1`:

```
            ┌──[2 rounds of +]── 2 ──[3 rounds of *]── 8
1 ──branch──┤
            └──────────── 1 ─────────[3 rounds of +]── 3
```

The two ends are `8` and `3`, and `log₂(8) = 3`. The logarithm is the link between two readings of the same graph. Its
famous law, that multiplying on one side is adding on the other, is just what joining two graphs looks like from each
side.

This works for every fraction, so `√2` and `1/2` are a row too, once we choose the positive root. It has gaps: no row
holds `3` in base two, because no fraction is `log₂(3)`. The rows come as close as you like without landing on it.

The base is a counting number, so each number on the trunk `1, 2, 3, ...` starts a branch of its own powers. Some
branches coincide: `4` and `8` are already on the branch of `2`. Every number from `2` up is a whole power of exactly
one first base, and different first bases never meet. Every prime is a first base, but so is `6`.

## What is put in by hand

* **The link between `+` and `*`.** Cut a rectangle in two, and the two areas add up to the whole:
  `a * (b + c) = a * b + a * c`. With that rule, and `1` changing nothing,
  multiplying by a number agrees with branching and adding. Without it,
  the `*` node can be an impostor. `a + b - 1` ignores order and grouping, and `1` changes nothing, but it says two
  times zero is `1`. So the rule does not follow from the others. It is assumed.
* **The values.** Most of the graphs act on ordinary numbers that are already there. The experiment does build the
  counting numbers and fractions from bare graphs, separately. It does not build the real numbers.
* **The positive root.** The graph allows both, and we pick.

## What it is not

It is not physics, and nothing in it predicts anything. Small recipes of this kind do give quaternions and the algebra
of a fermion, which is a pleasant surprise the first time. But listing *every* recipe of that size gives 32, of which 8
are quaternions, 15 are two by two matrices and 9 are degenerate. Small recipes reach interesting things because they
reach most small things.

It has close relatives, too. Graphs of `+` and branch are the subject of *graphical linear algebra*, and a similar pair
of nodes is the basis of the *ZX-calculus* for quantum circuits.

What is left is a way of seeing: one pair, two closings, and a branch. Counting, dividing, taking roots and taking
logarithms are what you get by asking the same thing from different places.

## Where the proofs are

| claim | file | theorems |
|---|---|---|
| no whole numbers cancel both ways | `Models.lean` | `int_no_valuePair` |
| opening settles the pair but not the sides, and `i` is one opening away | `Core.lean` | `opening_settled`, `reach_I` |
| what each move reaches | `Core.lean` | `reach_close`, `reach_complete_split`, `reach_settled`, `reach_all` |
| numbers and fractions as graphs | `Wires.lean` | `count_allows`, `count_seq`, `ratio_eq`, `one_over_zero`, `zero_over_zero` |
| the link, and the impostor | `Wires.lean` | `linked_iff`, `fed_eq_count`, `unlinked` |
| powers from the same graph | `Logs.lean` | `rounds_plus`, `rounds_times` |
| both sides equal | `Logs.lean` | `equal_sides_plus`, `equal_sides_times` |
| the logarithm, its law and its gaps | `Logs.lean` | `logRow_iff_logb`, `logRow_complete`, `logRow_mul`, `three_no_row`, `logRow_dense` |
| bases from one unit, and first bases | `Trunk.lean` | `grown_iff_logRow`, `same_branch_iff`, `first_unique`, `first_apart`, `six_first` |
| counting numbers and fractions from bare graphs | `Naturals.lean`, `Rationals.lean` | `Count.ind`, `rat_bijective` |
| the list of recipes | `Couplings.lean` | `fours_count`, `quaternion_anticommute`, `fermion_iff` |

The names in the list of recipes use the standard classification of such algebras, which is not proved here. The
[README](../README.md) describes the whole experiment.
