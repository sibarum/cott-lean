# Distinctions and alignment

Part of [AlgebraicPhysics](../README.md). The proofs are in [Alignment.lean](../Alignment.lean).

The search for [what holds the mass](../../tools/quark-loop/README.md) ran into a wall: if everything is 0, every + and every × is satisfied. So no graph of + and × rules out "nothing". Typing in a 1 would do it. This note is about a better way: **values are defined by how they differ**.

## 0 and 1

| Kept by | Which values |
|---|---|
| a + a = a | 0 |
| a × a = a | 0 and 1 |
| a × a = a, and **not** a + a = a | 1 |

A distinction here is a constraint that is refused. Nothing is typed in, and "nothing" is ruled out.

Two things that differ give a pair in the same way:

| Said without a number | What follows |
|---|---|
| a × a = a, b × b = b, a differs from b | a × b = 0 and a + b = 1: the pair {0, 1} |
| a × a = e, b × b = e, e × e = e, a differs from b | a × b = −1 and a + b = 0: the pair {1, −1} |

Settle one side and the other is settled. Nothing says which is which.

## Two kinds of differing

| | Inequality | Alignment |
|---|---|---|
| Looks at | the difference, b − a | the product, a × b |
| Gives | position | orientation |

Each cuts a space in two. Inequality gives an order, and not yet a distance. That part is an idea, and nothing is proved about it here.

## Alignment lives inside the constraints

In a larger number system a × b and b × a can differ. Their sum says how far a and b are aligned:

```
a x b + b x a = 2c        c = 1 the same way, 0 at right angles, -1 opposite
```

This works in any number of dimensions. Any finite number system is a table of products, so + and × with 0, 1 and −1 write all the usual ones. How much one pair already holds is proved in [NullPair.lean](../../Distinctions/NullPair.lean).

## What × keeps, in a larger system

In ordinary numbers a × a = a has the solutions 0 and 1. In a larger system it has more: **one for every direction**. If u × u = 1, then

```
p = (1 + u) / 2        p x p = p
```

and a + a = a still gives only 0. So "kept by × and not by +" still means that something is there, and the something can carry a direction. The one for u and the one for its opposite add to 1 and multiply to 0. They are a {0, 1} pair.

## The polarizer rule

Take p for the direction u and q for v, aligned by c. Then

```
p x q x p = (1 + c)/2 x p
```

The factor is 1 when they are aligned, 1/2 at right angles, 0 when opposite. With an angle θ between them it is cos²(θ/2), the rule for spin. Light has the same rule, with a filter's angle counted double.

**What is proved is the product.** That its factor is the share that gets through is a reading. [Distinctions](../../Distinctions/README.md) derives the squared rule from stated assumptions. Bell's experiment needs more: two particles that share one alignment.

## What it changes, and what is open

* The graph searches in [quark-loop](../../tools/quark-loop/README.md) used ordinary numbers, where a × b = b × a. Their verdicts hold there. That all zeros satisfy every graph holds in any system.
* If size is given as "p × p = p and not p + p = p", it is 1 in ordinary numbers and there is no empty state to fall into. A ripple in the size is known to exist, as the Higgs particle. Whether a fixed size can still ripple over larger distances was not run.
* When things jiggle, a broken constraint needs a cost. What a refused distinction costs is open.
* Are the left and right halves of a quark the p of one direction and the p of its opposite? Known physics does write them so (`chiral_projectors` in [Dirac.lean](../Dirac.lean)). One pair of ports gives the halves and the mass together ([quark-loop](../../tools/quark-loop/README.md#one-pair-for-the-halves-and-the-mass)).

Everything proved here is known mathematics.
