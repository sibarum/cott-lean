# Three atoms, a link for each pair

**The pulls of many atoms add if a step on a link moves its two atoms and their other links follow.** That rule is a choice: another way of keeping the triangle closed does not add.
In whole numbers without a common factor no loop with an odd number of links can close. With fractions, which `+`, `*` and undoing them reach, triangles of any shape can.

Expectations written first, and one change: [PROTOCOL.md](PROTOCOL.md). Program: [ThreeAtoms.java](ThreeAtoms.java), a few seconds. All numbers: [results.txt](results.txt).
Links, steps and ticks are as in [two-atoms](../two-atoms/README.md).

## Results

1. **Every triangle is off by -1.** The product of the links round it is a negative real number, whatever their hidden turns: minus the cosines of half the turns at the corners, multiplied.
2. **Links left alone open the triangle**, unless its three sides are equal. So something has to correct them.
3. **How it is corrected decides whether pulls add.** Pull of N atoms on one far atom, over the pull of one:

   | N | carry: atoms move, links follow | least change: links move, gaps closed as cheaply as possible |
   |---|---|---|
   | 2 | 2 | 1.33 |
   | 10 | 10 | 1.82 |
   | 1000 | 1000 | 2.00 |

   Carry is Newton's law for any number of bodies. With least change a lump never pulls more than twice as hard as one atom.
4. **`k` is the energy of the link.** `next = k current - previous` keeps the pull exactly `m / r^2` for every `k = 2 cosh(sqrt(2E))`. Below 2 the link is bound, at 2 it just escapes,
   above 2 it flies apart. Now `m = |w|^2 / 2 - E r`, so the strength is no longer the size of the step alone.
5. **A third atom changes `k`.** Of 1910 passes of a pair that starts at `k = 2`, 1158 left it bound and 752 flying apart. So bound pairs need no rule of their own.
6. **Odd loops do not close in whole numbers.** With 390 dots, 2,337,114 loops of four links close and none of three. With 102 dots, none of five either.

## Why odd loops do not close

A dot is `(x + iy, z) = (2 p q*, |p|^2 - |q|^2)` with no common factor in `p, q`. Either one of `|p|^2, |q|^2` is odd: then `z` is odd and `(x + y)/2` even. Or both are: then `z` is even and
`(x + y)/2` odd. If the places add to zero, there is an even number of each kind. So the number of links is even.

A triangle does close if one of its links has the common factor `1 + i`, which doubles the distance. Such a link has no neighbours in the count.

## What this leaves

- **Passed only on a choice**: *carry* says that places belong to atoms. That is natural, but nothing here forces it, and 3 shows that it matters.
- With *carry*, 3 and 5 are ordinary gravity between bodies, so they check the setting and are not discoveries. So are 1, 2 and 4, which are known mathematics.
- **Assumed:** that a step takes `2 r` ticks, and that all links have the same `m`.
- The rule for odd loops is for one shared grid. Atoms with grids of their own, at arbitrary turns, are not covered. Nothing yet says what whole numbers mean between two such grids.
- With *carry*, the other links in general need square roots, even with fractions. See below.

## With fractions

What `+` and `*` reach, with both undone, is every fraction, and with `i` every `a + b i` with fractions `a, b`. Program: [Fractions.java](Fractions.java), numbers:
[fractions.txt](fractions.txt). Written after the results above, without expectations set beforehand.

- **Triangles close.** For each of 300 random triangles there was one with all three links in fractions and every side within 0.003 radians of its direction. The rule for odd loops is
  about whole numbers with no common factor only.
- **Bound orbits of any size.** `k` can be any fraction, not only 1, 0 and -1. For `k = 199/100` the link goes round in 31.4 steps. The places lie on an ellipse with the other atom at its
  focus. For `k = 1` the place is back after 3 steps, and the pair after 6: a round in place is half a round of the pair.
- **Not settled: *carry* needs roots.** After a fraction step on one link, the other two had a fraction for both distances in none of 36,765 cases, and for one of them in 416. Their places are still
  fractions, but a link is a pair, and a pair needs its distance. A distance is what `d * d = n` asks for, a loop of `*` on itself. `cott-ledger` keeps such a loop exactly, with two answers.
