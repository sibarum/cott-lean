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
* **With both spins** the thirds are `−2/3`, `+1/3` and `+4/3`, for none, one and two electrons in the state. That is counted from the above and not run.

This is known: Su and Schrieffer [3] for thirds, and Su, Schrieffer and Heeger for halves, which describe the plastic polyacetylene [4]. **It is not a quark.** Nothing pulls these walls back together, they live on a line, and how full
the ring is was chosen. What went wrong: the first version sampled the pattern of 2 where it is always zero, and looked for walls with a method that had a seam in the ring.

## Sources

1. Novoselov, Geim and others, [Two-dimensional gas of massless Dirac fermions in graphene](https://arxiv.org/abs/cond-mat/0509330): a speed of about 10^6 m/s, and a shift of `π` (Berry's phase).
2. Jotzu and others, [Experimental realisation of the topological Haldane model](https://arxiv.org/abs/1406.7874).
3. Su and Schrieffer, [Fractionally charged excitations in charge-density-wave systems with commensurability 3](https://doi.org/10.1103/PhysRevLett.46.738), 1981.
4. Su, Schrieffer and Heeger, [Soliton excitations in polyacetylene](https://doi.org/10.1103/PhysRevB.22.2099), 1980.
