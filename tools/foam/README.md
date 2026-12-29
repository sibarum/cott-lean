# Does one defect in a 3D foam make the medium around it denser as 1/r?

**No.** In a spring foam, one defect moves its surroundings by an amount that falls as 1/r^2, and that motion leaves the average
density around it unchanged, apart from an even squeeze from the wall (about 1/box^3) and, in the glass, some short-range change
near a missing bubble. What density change there is depends on direction, falls as about 1/r^3 in FCC, and averages out. A settled debt does make a 1/r
profile, cleanly, in both media. But that is a *height*, not a density, and it is 1/r because the settling rule is the discrete
Laplace equation. So 1/r comes from the debt rule, not from the foam. To get gravity-like thickening, something further would have to
turn height into density, and neither model contains that.

Setup, predictions made beforehand, and every change: [PROTOCOL.md](PROTOCOL.md).

## Results, largest box (100 spacings, fitted from r = 4 to 25)

Brackets are 95% intervals. Glass is 5 seeds.

| Case | Predicted p | Found p, shell mean | Sign | Direction part, p | Steady with box? |
|---|---|---|---|---|---|
| A FCC oversized, density | none | **none detected** | denser, 1.1e-6, even | 3.00 +- 0.02 | yes |
| A FCC extra, density | none | **none detected** | denser, 3.9e-7, even | 2.92 +- 0.02 | yes; 2.82, 2.89, 2.91, 2.92 |
| A FCC missing, density | none | **none detected** | thinner, 2.8e-7, even | 2.98 +- 0.02 | yes |
| A glass oversized, density | none | **undetermined** [0.2, 4.4] | mostly denser, noisy | 1.6 +- 0.9 | no: 2.4, 2.1, 2.7, 1.6 |
| A glass extra, density | none | **none detected** | mixed, noisy | 2.7 +- 0.4 | no: 1.7, 3.0, 2.3, 2.7 |
| A glass missing, density | none | **undetermined, steep** [4.0, 8] | denser inside r = 7, thinner far out | 3.0 +- 0.5 | no: 1.3, 3.1, 3.5, 3.0 |
| A FCC outward displacement | 2 | 2.02, 2.01, 2.01 (each within 0.05) | out, out, in | 2.02, 1.96, 2.00 | yes |
| A glass outward displacement | 2 | 2.04 [1.98, 2.11], 2.18 [2.03, 2.31], 1.93 [1.85, 2.01] | out, out, in | 1.7, 2.1, 2.3 | yes, from box 60 |
| B FCC height | 1 | **1.00** [1.00, 1.00] | lower near the debt | 2.9 +- 0.7 | yes, all four boxes |
| B glass height | 1 | **1.00** [1.00, 1.00] | lower near the debt | 1.97 +- 0.02 | yes; 0.99, 1.00, 1.00, 1.00 |
| Controls, all | zero | below 2e-11 | none | none | yes |

Displacements are listed oversized, extra, missing. The displacement rows cross-check the density ones. "Direction part" is the total spread within a shell, so
in the glass it includes disorder. One glass seed (3, oversized) showed no displacement falloff of its own.

**How much direction matters.** At r = 10 in the largest box, the density spread within a shell is 13 to 20 times the balanced mean in FCC and
60 to 340 times in the glass. For the height it is the other way round: the spread is 0.04% of the mean in FCC and 1.7% in the glass.

**Strength of B in FCC**: -0.02813/r, as predicted (-1/(8 sqrt2 pi)). In the glass it is -0.0343/r, which was not predicted.

![density](results/density.svg)
![displacement](results/displacement.svg)
![height](results/height.svg)

## Could a weak 1/r be hiding?

These two checks were thought of after seeing the results ([Extra.java](Extra.java), [extra.txt](results/extra.txt)).

- FCC. The direction-balanced mean does drift slightly with r, enough to pass the detection test at 100 spacings. Multiplied by
  box^3, all four boxes fall on one curve in r/box. So the drift belongs to the wall, and it vanishes in a large box. A 1/r made by
  the defect would keep its size.
- Glass. If density = k/r, then at 100 spacings k is (0.6 +- 1.6)e-4 for oversized, (0.6 +- 2.1)e-4 for extra and (2.0 +- 4.1)e-4 for missing.
  None differs from zero. This is a limit, not proof of zero: a k/r below about 2e-4 (6e-4 for missing) would not be seen.

## What follows from known mathematics, and what does not

Follows, so these are checks of the code rather than discoveries:

- B is 1/r in any uniform 3D network: the point solution of Laplace's equation. The FCC strength follows too.
- A has displacement 1/r^2 and no average density change far away: linear elasticity of a point source. In a direction-dependent
  crystal the density change is 1/r^3 times a pattern that averages to zero.
- The even squeeze of size 1/box^3 is the effect of a clamped wall.

Does not follow, and was measured:

- That these laws already hold from 4 spacings out, with a strong, nonlinear defect.
- The strengths in A, and the strength of B in the glass.
- The glass's behaviour near the defect, including the extra density around a missing bubble. That is steep, and largely from one seed (5).
- In the glass a defect can set off small rearrangements far away (seed 3, oversized, near r = 25). They are the bumps in the plots.

## Where the predictions missed

- The direction part in the glass was predicted at p = 3. The rearrangements make the measured values scatter from 1.6 to 3.0 and
  they are not steady, so this is **not confirmed**.
- FCC extra has a direction part of 2.92 +- 0.02, just short of 3, creeping up as the box grows.

## Limits

- Springs are never removed, so a spring can pull, where real bubbles in contact only push.
- One stiffness, one filling (0.85) and one glass recipe. Nothing here tests a foam that flows or coarsens, or one whose bubbles
  can change size in answer to a debt.
- The box sizes for one glass seed are cut from one packing, so they are not independent of each other.

## Checks and files

- [DebtsCheck.java](DebtsCheck.java) compares the solver with the real `Debts.java` on 24 small graphs: worst difference 8e-14
  ([debts-check.txt](results/debts-check.txt)).
- [FoamDefect.java](FoamDefect.java) runs and fits everything, and [Plots.java](Plots.java) draws. How to run is at the top of each.
- `results/`: [report.txt](results/report.txt) has every fit, `fits.csv` adds each seed, `shells.csv` has the profiles,
  `scan.csv` the fit at every p, and `log-*.txt` the runs.
