# Three atoms, a link for each pair: what is expected

Written 2026-12-29, before the program existed. These come from working it through on paper, so the program checks the working. Changes go under "Changes".

The links AB, BC, CA are pairs `u` as in [two-atoms](../two-atoms/README.md), with places that must add to zero. Left alone, a link steps by the same `w`, a step takes `2 r` ticks,
and it pulls with `m = |w|^2 / 2`.

1. **The loop is off by -1.** Multiply the three products `u1* u2`, `u2* u3`, `u3* u1` round a triangle. The result does not depend on the hidden turns, and is a negative real number for
   every triangle.
2. **Links left alone do not keep the triangle closed**, except when the three distances are equal.
3. **Pulls add only for one way of closing it.** Two ways are compared, by the pull of a lump of N atoms on one far atom, as a multiple of the pull of one:
   - *carry*: a step on a link moves its two atoms, half each, and their other links follow. Expected: N.
   - *least change*: every link takes its own step and the gaps are then closed by the smallest total change. Expected: 2N / (N + 1), which never passes 2.
4. **`k` is the energy of the link.** With `next = k current - previous` and `k = 2 cosh(sqrt(2E))`, `E = v^2/2 - m/r`, the pull is still exactly `m / r^2`, now with
   `m = |w|^2 / 2 - E r`. So `k < 2` is bound and `k > 2` flies apart.
5. **A third atom changes `k`.** Start two atoms at `k = 2` and let a third pass, with *carry*. The pair ends bound in some runs and unbound in the others.
6. **Whole numbers.** Some triangles close with all three links in whole numbers. Not known beforehand: how many of them can take one neighbour step on every link and still close.

**The gravity sketch passes** if 3 gives N for a rule that is forced. If the rule has to be chosen, it passes only on that choice.

## Changes

1. After the first run: part 6 gave exactly none, which was not expected. Working out why gave the even and odd rule, and part 7 was added to test it. A column title in part 3 was corrected. No
   earlier part was changed.
