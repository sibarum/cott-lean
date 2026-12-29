# Foam defect test: protocol and predictions

Written 2026-12-28, before any code for it existed or anything was run. Changes after the first full run go under
"Changes", with the reason, and nothing above that heading is edited.

**Question.** Does one defect in a 3D foam make the surrounding medium denser in proportion to 1/r?

## Setup

- **Box**: a ball, 40, 60, 80 and 100 bubble spacings across, centred on the defect. A spacing is the mean bond length.
- **FCC**: 12 neighbours each. **Glass**: 50:50 bubbles of sizes 1 and 1.4, random start, pushed apart to lowest energy
  in a periodic cube; bubbles that overlap are neighbours. 5 seeds. For one seed all box sizes are cut from one packing.
- Both media fill 0.85 of space (counting overlaps twice), so every bubble is squeezed, as in a foam. Without the
  squeeze a missing bubble would do nothing at all.
- **Model A**: a spring of stiffness 1 on every neighbour pair, resting length = sum of the two radii, real distances (not
  linearised). The neighbour list is fixed. Nodes outside the ball are clamped. Defects:
  a. the centre bubble's radius times 1.5; b. a bubble of mean size put in a hole at the centre; c. the centre bubble removed.
  In a and b the changed bubble is joined to every bubble it overlaps. Every run starts from positions jiggled by 0.01.
- **Density change** at a node: best-fit linear map of its neighbour vectors, before to after; 1/det - 1.
- **Model B**: spare -1 at the centre node, +1/(number of boundary nodes) at each node with a neighbour outside the
  ball. All links plain. Height solves the same equations as `Debts.settle`.
- **Controls**: A, the same jiggle and relaxation without a defect. B, no debt, from random starting heights.

## Measuring

- Shells one spacing wide, from r = 4 to a quarter of the box. Two averages: the plain mean over nodes (primary), and
  a direction-balanced mean (the constant in a least-squares fit of all spherical harmonics to l = 6), because lattice
  shells sample directions unevenly.
- Fit `a + c * mean(r^-p)`, all three free. `a` is the boundary correction: a clamped or evenly repaid ball adds a
  constant to both quantities. Shells weighted by their scatter; 95% interval on p from the profile, widened if the fit is
  worse than the scatter. For the glass, profiles are averaged over seeds, and p per seed is reported too.
- p is searched from 0.2 to 8. If the interval runs to an end of that range, p is **undetermined**. The term must also beat
  a plain constant (F test, 95%), or the result is **no falloff detected**.
- Direction: rms over a shell about its mean, total and the smooth part (l = 1 to 6), each fitted with `c * r^-p`.
- Cross-check in A: outward displacement, fitted with `a*r + c*r^-p` (`a*r` is the uniform squeeze from the wall).

## Predictions

| Case | Shell mean of density or height | Direction part | Sign |
|---|---|---|---|
| A, FCC, a and b | **no power law**: a constant ~ 1/box^3; plain mean may show leftover ~ 1/r^3 of either sign from uneven sampling, the balanced mean less | p = 3, much larger than the mean | constant is denser |
| A, FCC, c | the same | p = 3 | constant is thinner |
| A, glass, a and b | **no power law**: constant ~ 1/box^3 plus noise | p = 3 | constant is denser |
| A, glass, c | the same | p = 3 | constant is thinner |
| A, outward displacement, all | p = 2 | | out for a, b; in for c |
| B, FCC | **p = 1**, c = -1/(8 sqrt2 pi) = -0.0281 | smooth part p = 3 | lower near the debt |
| B, glass | **p = 1**, c not predicted | node to node p = 2 | lower near the debt |
| Controls | zero to solver accuracy | zero | none |

Why. A: around a point source of push in a uniform elastic body the displacement falls as 1/r^2, and the volume change it
makes is zero everywhere outside the source if the body is isotropic. If it is not (FCC), the volume change is
1/r^3 times a pattern whose average over directions is zero. B: settling is the discrete Laplace equation, whose point solution in 3D is 1/r.
So A should answer no. B should give 1/r, but of a height, not of a density.

## Changes

1. Before the first full run, after a trial at 24 and 32 spacings with one glass seed. The glass control did **not**
   come back: a jiggle of 0.01 tipped soft spots into another resting state, with density changes up to 0.46 and no
   defect at all. FCC came back to 1e-12. The jiggle is now 0.0001 and the solver's first step is limited to a total length of 0.2
   instead of 50, for both media and every case. No fit had been seen.
2. At the same time, for speed: the glass is pushed apart until the worst force is 1e-4, not 1e-6. Its neighbour list is then
   frozen and the reference relaxed to 1e-11 as before, so every measurement still starts from exact balance.
3. Also before the first full run: the relaxer sometimes stopped early (worst force 1.4e-5) because rounding in the total
   energy hid small gains. It now sums the change bond by bond. The physics is unchanged.
4. Also before the first full run, after trials at 32 and 40 spacings (two glass seeds), whose fits **had** been seen. Two flaws in the medium:
   - Bubbles with fewer than 4 neighbours hold nothing up and float freely, so the density at them means nothing (it came
     out infinite in a control). They are now taken out of the glass, repeatedly, before anything is measured.
   - With a fixed neighbour list the extra bubble could slide through bubbles it was not joined to. Now, after relaxing, any pair
     that overlaps and is not yet joined is joined, and it is relaxed again until there is none. This goes for references,
     controls and defects alike. Springs are never removed, so one can still pull.
