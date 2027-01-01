# Electrons in a crystal

What the constraints say about many electrons. All of it is known physics (the simplest model of graphene, and Haldane's), so it checks how far the setting carries. **These are programs, not proofs.**

## Graphene ([Graphene.py](Graphene.py), about 10 seconds, [results](graphene-results.txt))

**One rule:** energy times the number at a node is the sum of the numbers at its three neighbours, each turned by its link. Energies are counted in hops. No two electrons share a state, and they do not repel each other.

| | found | expected |
|---|---|---|
| energy near the two special momenta | `√((v p)² + m²)`, `v = √3/2`, to 0.1% up to `p = 0.1` | the same |
| speed, with `t` = 2.8 eV and 0.246 nm put in | 0.91 x 10^6 m/s | measured: about 10^6 m/s [1] |
| gap when one kind of node costs `m` more and the other `m` less | `2 m` | the same |
| once round the special momentum | `−1.0000` | `−1` |
| lowest levels in a field | `0`, 0.212, 0.299, 0.365 | `0`, 0.213, 0.301, 0.369 |
| gap closes, for `w` = 0.1 | at `m` = 0.5196 | `3√3 w` = 0.5196 |

* **No mass without a difference.** The two kinds of node, A and B, are the electron's two halves here. If they are alike, it behaves as if it had no mass, and there is no gap.
* **The half turn is there.** Once round the special momentum gives `−1`. Three places on the way round give `−1/8`, which is `round_star` in [`Star.lean`](../../AlgebraicPhysics/Star.lean). With `m` the turn is
  `π (1 − m / energy)` instead, so the `−1` needs that no mass is there. It is why a field leaves one level at exactly `0`, where a square grid has none, and the shift has been measured in graphene [1].
* **The added term of the proton runs has a relative here.** `w` is a hop to the next node of the same kind that gives A and B opposite masses at the two special momenta. When it is stronger than `m`, the inside has a gap and each edge has one line
  of states right through it. That is decided by a whole number, 1 or 0, which changes only where the gap closes. Random energies on every node, up to 1 hop, did not change it in any of 6 crystals. Haldane's model has been built with cold atoms [2].

**What went wrong.** The first run had one sign backwards in the ribbon that the edges are read from. It showed because the ribbon did not match the endless grid. The ribbon with its edges joined now matches to rounding.

**Which way round the halves go.** For a quark the halves are left and right, motion keeps them apart and mass couples them. For A and B it is the other way: motion couples them, and mass is what sets them apart. The two are the same pair of
constraints with `p` and `m` traded, and both give `E² = p² + m²`.

**Not here:** electrons that repel each other, and why `t`, the grid or the charge are what they are. An electron in a crystal is not the bare one, so none of this says what gives an electron its own mass.

## Pieces of a charge ([Ends.py](Ends.py), about 8 seconds, [results](ends-results.txt))

A ring of nodes whose hops follow a pattern that repeats every 2 or every 3 nodes. A **wall** is where the pattern slips by one node. Its charge is the number of electrons near it, less the even share. Electrons have one spin here.

| | wall with its state empty | with one electron in it |
|---|---|---|
| every 2, half full | `−1/2` | `+1/2` |
| every 3, a third full | `−1/3` | `+2/3` |

* **The electrons are whole.** The thirds belong to the walls. The charge does not depend on how wide or strong the wall is, and an empty wall stays near `−1/3` with hops up to 20% off at random (0.017 from ring to ring).
  A filled one is less steady there, `+0.57 ± 0.22`: the added electron sometimes settles elsewhere on the rough ring.
* **Three walls or none.** On a ring of 3 `L` nodes the pattern must meet itself, so walls come in threes, or as one and one that slips back. Three empty walls carry `−1/3` each, `−1` together. This is `stands_alone` in
  [`Defects.lean`](../../AlgebraicPhysics/Defects.lean) for a slip in place of a turn.
* **Nobody has to put them in.** Let each hop grow with the electrons that share it, at a cost. From random starts the ring then makes the pattern by itself, every 2 when half full and every 3 when a third full. With one node too many it also
  makes the wall, with charges of `−0.499` and `−0.333`. The energy is lowest that way.
* **With both spins** the thirds are `−2/3`, `+1/3` and `+4/3`, for none, one and two electrons in the state. They are run [below](#walls-with-both-spins-spinspy-about-45-seconds-results), and the last one splits.

This is known: Su and Schrieffer [3] for thirds, and Su, Schrieffer and Heeger for halves, which describe the plastic polyacetylene [4]. **It is not a quark.** Nothing pulls these walls back together (the next section adds a pull), they live on a line, and how full
the ring is was chosen. What went wrong: the first version sampled the pattern of 2 where it is always zero, and looked for walls with a method that had a seam in the ring.

## Walls with a pull ([Pull.py](Pull.py), about 35 seconds, [results](pull-results.txt))

A pattern that repeats every 3 can sit in three places, A, B and C, and a wall is where one changes to the next. Here A is made slightly cheaper, by an amount `lean` **put in by hand**. One spin, a third full, 180 nodes.

| | `lean` 0 | 0.003 | 0.01 |
|---|---|---|---|
| a wall and its opposite, held apart: energy for each further node | 0 | 0.00071 | 0.00223 |
| what B costs more than A for a node, from whole rings | 0 | 0.00071 | 0.00223 |
| it is cheaper to snap | never | just past 60 nodes | between 24 and 36 |
| three empty walls let go: spread of the charge | 20 nodes, they stay apart | 9.4 | 6.0, and 5.2 at a slightly lower energy |
| charge of one wall, held far from the other | `−0.333` | `−0.322` | `−0.286` |

* **The pull does not fade.** The energy grows in a straight line from about 18 nodes on, with the slope that was expected.
* **Three walls hold together.** Empty ones come to rest as one lump of charge `−1`. It does not fall into a point.
* **Snapping gives whole charges.** With A put back between two held walls, each has a new wall beside it, and the charge of each pair is 0.
* **One electron breaks into three by itself.** This was not expected beforehand. Take one electron out of a ring with no walls and no lean: three walls of `−1/3` form and move apart. The energy is the same as for three walls put in, to four decimals.
  Put one electron in, and three walls of `+1/3` form, which slip the other way.

**What speaks against it as a picture of quarks:**

* **A proton made of `+2/3`, `+2/3` and `−1/3` does not last.** This was expected to work, and it fails. Once the hops can settle, a filled wall splits into two walls of `+1/3` that slip the other way. One of the four then cancels the `−1/3`. What is left is
  three walls of `+1/3`, with a charge of `+1` and a lower energy, with a lean or without. The `+2/3` of the section above holds for hops that are fixed.
* **The thirds are no longer exact.** With a lean, B is not a shifted copy of A any more, and one wall carries `−0.286`, not `−1/3`. Only whole lumps keep an exact charge. Quarks are held together and their thirds are exact.
* **Nothing keeps a neutron.** Three walls with one filled vanish completely, with a lean or without: the filled one splits into two of `+1/3`, and they cancel the other two. Nothing but charge protects a lump. That they vanish was expected.
* **The ring seldom finds the snap by itself.** Of 12 random starts for each lean above 0, 2 ended snapped and 1 or 2 with the line. The rest stuck at higher energies. None ended lower than the better of the two. So that snapping is cheapest is shown,
  and that it happens by itself is not.

The pull is known physics. When two patterns cost differently, walls cannot be alone; this describes the *cis* form of polyacetylene [5]. Brazovskii describes walls held by a constant force from neighbouring chains [6]. No source was found for three walls of a
third held this way, after two searches.

**What went wrong.** The first version measured only the charge and the spread of the lump with two filled walls. Both looked right, and it was written down as a proton-like lump. Counting the walls showed that it was not.

## Walls with both spins ([Spins.py](Spins.py), about 45 seconds, [results](spins-results.txt))

The same ring and the same hops, but each state now holds one electron of each spin. Every ring was settled from three or four different starts, and the lowest energy counts.

**One wall alone.** Two kinds do not split, which one spin could not give:

| charge | spin | | |
|---|---|---|---|
| `+2/3` | 0 | slips back | stays whole |
| `−1/3` | 1/2 | slips back | stays whole |
| `−2/3` | 0 | slips forward | stays whole, the opposite of the first |
| `+1/3` | 1/2 | slips forward | stays whole, the opposite of the second |
| `+4/3`, `−4/3` | 0 | | split into two of `+2/3`, two of `−2/3` |

So the walls that slip back have the charges of an up and a down quark. The spin fits for the down only: an up quark has 1/2 as well.

**Sets of three**, with the charge and spin of the whole fixed:

| like | found, lowest of four starts | |
|---|---|---|
| down down down: `−1`, spin 3/2 | three walls of `−1/3`, each with spin 1/2, for every `lean`. Found only from the start with those three walls; the other starts stuck higher | holds |
| up up up: `+2`, spin 0 | three walls of `+2/3`, for every `lean`. They close up as it grows | holds, but in nature the spin is 3/2 |
| up up down: `+1`, spin 1/2 | one lump with no slip, or `+2/3` and `+1/3` apart at nearly the same energy when `lean` is 0 | **fails** |
| up down down: 0, spins cancel | nothing | **fails** |
| up down down: 0, spin 1 | a neutral lump that slips one whole step. At `lean` 0, `−1/3` and `+1/3` apart are close to it in energy | not three walls |

* **Why the proton fails.** An up and a down together slip two nodes back, which on a pattern of 3 is the same as one forward. So they can become one wall of `+1/3`. Far apart, `+2/3 +2/3 −1/3` costs 0.044 hops more than `+2/3` and `+1/3`.
* **What is missing** is something that tells two walls back from one wall forward. Quarks have it: the number of quarks less the number of antiquarks never changes. Here three slips count as none, and nothing else is counted. What would keep such a count is in [`Counting.lean`](../../AlgebraicPhysics/Counting.lean).
* **Expected and found:** which walls stay whole, which split, and that the proton fails for this reason. That one lump would do as well as two walls was not expected.

Walls of `2/3` without spin and `1/3` with spin are the kinds known for a chain a third full [3]. That one particle put into a pattern of `N` breaks into `N` pieces is known for magnetic chains [7]. **Not checked:** longer rings, other values for how soft the
hops are, and electrons that repel each other.

## Sources

1. Novoselov, Geim and others, [Two-dimensional gas of massless Dirac fermions in graphene](https://arxiv.org/abs/cond-mat/0509330): a speed of about 10^6 m/s, and a shift of `π` (Berry's phase).
2. Jotzu and others, [Experimental realisation of the topological Haldane model](https://arxiv.org/abs/1406.7874).
3. Su and Schrieffer, [Fractionally charged excitations in charge-density-wave systems with commensurability 3](https://doi.org/10.1103/PhysRevLett.46.738), 1981.
4. Su, Schrieffer and Heeger, [Soliton excitations in polyacetylene](https://doi.org/10.1103/PhysRevB.22.2099), 1980.
5. Thies, [From relativistic quantum fields to condensed matter and back again](https://arxiv.org/abs/hep-th/0601049): the two patterns of *cis*-polyacetylene and the model for them.
6. Brazovskii, [Topological confinement of spins and charges](https://arxiv.org/abs/cond-mat/0204147).
7. [Excitations with fractional spin less than 1/2 in frustrated magnetoelastic chains](https://arxiv.org/abs/cond-mat/0608326).
