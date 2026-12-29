# A lump of sources with independent orientations

**Pass.** One atom gives a very uneven field, but a lump whose atoms each have their own orientation gives an even 1/r. The unevenness falls as 1/sqrt(N), with
no sign of levelling off up to 1000 atoms. The same lump with every atom lined up does level off.

Pass mark and predictions, written first: [LUMP-PROTOCOL.md](LUMP-PROTOCOL.md). All numbers: [lump-results.txt](lump-results.txt). Program:
[CountLump.java](CountLump.java), a few seconds to run.

## Result

Spread of arrivals over 500 directions at r = 1600, mean of three lumps. The mark was under 0.10 at every distance.

| Probe radius | 1 atom | 10 | 100 | 1000 turned | 1000 lined up, radius 10 | 1000 lined up, radius 40 |
|---|---|---|---|---|---|---|
| 8 | 2.40 | 0.75 | 0.24 | **0.077** | 1.15 | 0.17 |
| 16 | 0.81 | 0.26 | 0.082 | **0.026** | 0.60 | 0.13 |
| 32 | 0.26 | 0.085 | 0.027 | **0.008** | 0.22 | 0.09 |

- **Turned:** every probe size passes. The mean falls as r^-p with p = 1.006, 1.004 and 1.000, and sqrt(N) times the spread is steady to 7%.
- **Lined up:** past about 100 atoms, more of them hardly help. Their empty tubes run side by side and are wider than the lump. The wide lump also levels off, later.
- **The push** (the difference across the probe, which goes as 1/r^2) is much harder. For 1000 turned atoms and radius 32 its noise is 1% of it at r = 100, 32% at 800 and 97% at 1600.

All four predictions held.

## What it does and does not say

- With independent turns this is the law of averages. Any source whose average is k/r would pass, so it removes the objection to the count and is **not evidence for it**.
- No fixed number of atoms is enough for ever. For the same evenness N has to grow as r for the field, and as r^3 for the push. Few atoms, far away, should give a grainy pull.
  How large that is cannot be said, since nothing yet fixes the length of a step.
- The turns are arbitrary, so the atoms do not share one grid of places. Each has its own.
- Still assumed: atoms restart the count every tick. Nothing here moves.
