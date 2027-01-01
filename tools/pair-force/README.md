# A nuclear-type force from turns on links, with a real scale

**Turns on links that act on pairs give a force that holds two charges together and does not fall off with distance.** One measured number fixes the size of a step. A second number, not fitted,
then comes out as published.

Program: [PairForce.java](PairForce.java), about 10 seconds. All numbers: [results.txt](results.txt). The expected values are at the top of the program and were written before the first run, from
memory of published work. Nothing was changed after it. The published values below were looked up afterwards and replace the remembered ones; see [Sources](#sources).

**What is on the grid:** four directions, a unit quaternion on every link, and one rule: links are likelier the smaller the turn round each unit square. **One number is put in**, `b`, how strongly.
No charge, size, pull or temperature is put in.

| | b = 2.2 | 2.3 | 2.4 |
|---|---|---|---|
| mean cosine of a unit square | 0.5691 | 0.6022 | 0.6302 |
| published | 0.569, no source found | 0.602, no source found | 0.630 [1] |
| sqrt(K), K the lasting pull, per step | 0.479 +- 0.013 | 0.375 +- 0.004 | 0.269 +- 0.003 |
| published [2] | 0.467 | 0.369 | 0.266 to 0.269 |

**The pull lets go when warm**, at b = 2.30 for 4 steps of time (published 2.299 [3]) and between 2.36 and 2.38 for 5 (published 2.371 [3]).

## The scale

- **Set:** sqrt(K) = 440 MeV, the usual value for the pull between quarks. It is an estimate from the masses of light particles, and a review [4] gives about 430. That is a force of about 1.6 x 10^5 newtons, the weight of 16 tonnes. A step is then 0.21, 0.17 and 0.12 fm at the three `b`.
- **Checked:** the temperature at which it lets go, over sqrt(K), is 0.67 to 0.69 with 4 steps and 0.68 to 0.70 with 5. That is 290 to 310 MeV.
  Published [3]: 0.682 with 4 steps, 0.692 with 5, and 0.709 for ever finer grids.
- **A large number from an ordinary one.** The step shrinks exponentially as `b` grows. By the leading formula it would be the Planck length at b of about 19, a strength of about 1/60.
  This is worked out and not simulated.

## What this is not

- **Known physics**: SU(2) lattice gauge theory. It checks that the setting, turns on links and only loops counting, does what it should.
- **Not the strong force itself**, which acts on triples (see below) and has quarks. Without quarks, triples let go near 270 MeV, and with them near 155 [5]. So a scale taken from here is right to a factor of about 2.
- **No neutron.** The mass of the neutron is about twice sqrt(K), and nothing here says so.
- Why the rule about squares, and why `b` has the value it has, are open.

# The same with triples: the strong force without quarks

**It works the same way, and the second number again comes out near the published ones, 1 to 7% low.** Program: [TripleForce.java](TripleForce.java), about 90 seconds. All numbers:
[triple-results.txt](triple-results.txt). Expected values are at the top of the program, written before the first run from memory. Nothing was changed after it.

| | b = 5.7 | 5.8 | 5.9 |
|---|---|---|---|
| a third of the trace of a unit square | 0.5495 | 0.5677 | 0.5820 |
| published [1, 6] | 0.549 | 0.568 | 0.582 |
| sqrt(K), per step | 0.402 +- 0.003 | 0.333 +- 0.003 | 0.274 +- 0.002 |
| published [1, 6, 7] | 0.388 to 0.410 | 0.315 to 0.330 | 0.261 to 0.270 |

- **The pull lets go** at b = 5.69 for 4 steps of time (published 5.692 [3, 8]) and about 5.80 for 5 (published 5.800 [3]).
- **Set:** sqrt(K) = 440 MeV makes a step 0.18, 0.15 and 0.12 fm.
- **Checked:** the temperature over sqrt(K) is 0.61 to 0.62 with 4 steps and 0.60 with 5, or 264 to 273 MeV.
  Published with 4 steps: 0.598 [8] and 0.630 [3]. With 5: 0.637 [3], so ours is about 6% low there. For ever finer grids: 0.629 [8] and 0.646 [3], or 277 to 284 MeV.
- The published values for the pull differ by up to 6%, more than their quoted errors. Ours is inside that range at 5.7 and about 1% above it at 5.8 and 5.9.

**What carries over.** The scale: one step in fm, from one measured number, good to about 5% within this setting. **What does not:** quarks are missing, and with them the temperature is near 155 MeV. So
there is still no neutron, and nothing here gives its mass or how hard two neutrons push each other apart.

# What a warm line hides

**As the grid warms, a line costs less per step, by about the amount that counting its wiggles predicts.** Near letting go, a step of line hides about 0.85 bits. Program:
[WarmLine.java](WarmLine.java), pairs at b = 2.4, about 40 minutes. All numbers: [warm-line-results.txt](warm-line-results.txt). Expected values are at the top of the program and were written before the
run. Smoothing and grid widths were chosen after a short trial with other seeds.

Counted, for a line without thickness (known, string theory, quoted from memory and not looked up): `k(T) = K sqrt(1 - T^2/T0^2)`, `T0^2 = 3K / 2 pi`.

| steps of time | cost per step over K | counted, sqrt(K) = 0.266 |
|---|---|---|
| 12 | 0.854 +- 0.017 | 0.891 |
| 10 | 0.816 +- 0.019 | 0.839 |
| 8 | 0.717 +- 0.018 | 0.733 |
| 7 | 0.577 +- 0.012 | 0.629 |
| 6 | 0.379 +- 0.012 | 0.422 |

- **The mark set beforehand was met:** no point is more than 2.3 errors outside the range of K measured earlier (0.263 to 0.269).
- **All five are low**, so K was measured separately, cold: [ColdLine.java](ColdLine.java), 4 minutes, [cold-line-results.txt](cold-line-results.txt). sqrt(K) = 0.2655 +- 0.0009, in line with the published
  0.266 to 0.269. **With it the counted curve misses its mark, narrowly:** chi^2 13.9 for 5 points, against the 11.1 set before the run.
- **Where it misses:** at 12, 10 and 8 steps the cost is 2 to 4% below the count, within 1 to 2 errors. At 7 and 6, near letting go, it is 8 and 9% below, 3 to 4 errors. So the count is close when cold and too
  high when warm. **The size of the step explains it**, see below.
- **How firm this is:** the cold fit holds the 1/distance term at pi/12. Left free, sqrt(K) = 0.2621 +- 0.0018, and the curve would then pass.
- **A cost that stays flat is ruled out**, and so is the first correction alone, `K - pi T^2 / 3` (chi^2 112 for 4 at its best K). Both comparisons were made after the run.
- **Hidden per step of line:** 0.23 +- 0.16, 0.41 +- 0.11, 0.80 +- 0.12 and 0.85 +- 0.07 bits, between 12, 10, 8, 7 and 6 steps of time.
- This is known physics. The rule about squares, and with it the energy, is put in.

## The miss comes from the step

**With a finer step the line costs what counting says.** The same length of line, about 0.83 fm round, at three sizes of step. Program: [StepSize.java](StepSize.java), about 45 minutes. All numbers:
[step-size-results.txt](step-size-results.txt). Windows, expected values and the rule for the verdict are at the top of the program and were written before the run.

| b | steps round | step | cold sqrt(K) | cost over counted |
|---|---|---|---|---|
| 2.3 | 5 | 0.17 fm | 0.3740 +- 0.0008 | 0.883 +- 0.013 |
| 2.4 | 7 | 0.12 fm | 0.2657 +- 0.0008 | 0.941 +- 0.023 |
| 2.5 | 10 | 0.084 fm | 0.1865 +- 0.0010 | 1.000 +- 0.037 |

- **A miss that fades as the square of the step fits** (chi^2 0.6 for 2). **One that stays the same does not** (12.0, out above 5.99).
- For ever finer grids, 1.02 +- 0.04 of the count. So nothing is left to explain, and a part that belongs to the line, such as its thickness, could still hide there if it is below about 5%.
- The point at 2.4 was measured again with new seeds. It came out 6% low, against 8% before, the same within errors.
- One length was tested, at 0.78 of the temperature where the count reaches 0. Closer to letting go was not.

# The same with single numbers: the electric force and light

**The same rule gives a pull that fades, and a ripple without mass, when turns act on single numbers and small turns are strongly favored.** Program: [SingleForce.java](SingleForce.java), five parts of under 40 seconds each.
All numbers: [single-results.txt](single-results.txt). Expected values are at the top of the program, written before the first run from memory. What was added later is marked there.

**There is a sudden change** between b = 1.00 and 1.01 on a small grid. Published: 1.0111 [14].

**Below it the pull lasts**, as for pairs and triples. At b = 1.00 it is 0.293, 0.226, 0.195 and 0.179 at 2, 3, 4 and 5 steps. One that fades would fall by a factor of 5 over the last three.

**Above it the pull fades**, as that of a still charge on the same grid. `a` is the share of that pull, and from 3 to 5 steps it is the same within about two errors:

| b | 1.05 | 1.10 | 1.50 | 2.00 | 10 |
|---|---|---|---|---|---|
| a, at 3 steps | 0.130 +- 0.003 | 0.108 +- 0.002 | 0.0659 +- 0.0007 | 0.0468 +- 0.0005 | 0.0082 +- 0.0001 |
| published [15] | 0.1261 | 0.1107 | 0.0667 | 0.0464 | 0.00817 |

Near the change, at 2 steps, it is 3 to 5% higher than published. That work leaves out the shortest distances there, because they do not fit.

**The ripple**, as a wave that crosses the grid once:

| b | mass^2 | part along its path, at once | the same two steps later | across, two steps later |
|---|---|---|---|---|
| 0.90 | 19 +- 1, read early, so likely too high | 0.99 | nothing left to see | nothing left to see |
| 1.00 | 2.5 +- 0.3, still falling | 0.93 | 0.031 +- 0.003 | 0.036 +- 0.003 |
| 1.10 | 0.003 +- 0.008 | 0.28 | -0.001 +- 0.001 | 0.260 +- 0.003 |
| 1.50 | 0.010 +- 0.011 | 0.08 | 0.000 +- 0.000 | 0.324 +- 0.005 |

All parts are over the one across at the start. So above the change the ripple has no mass that we can see, and only the two directions across its path travel. Those are the two polarizations of light. Below the change it is heavy and has three.

**What did not go as expected:** the first way to read the pull, from short loops, drifted with distance even at b = 10, where the answer is known. Loops that short had not settled. Charges held for the whole time of the grid replaced it. One reading of the ripple
at b = 10 was 4 errors off, and five times the data put it back. Expected were an `a` of up to 0.2 near the change, and published values stop at about 0.15.

**What this is not**

- **Known physics**: compact U(1) lattice gauge theory. It checks the setting and is not a discovery.
- **Not why the electric force is as weak as it is.** `b` is put in. Nature's 1/137 would need b of about 11.
- **No electrons.** The charges are held still, and the links do not feel them. So nothing here shows light turning into particles.
- **Not by itself the light of the quantum note.** See the next part.

# The ripple at a filter

**At filters made of links, the ripple does what the [quantum note's filter](../../Distinctions/Filter.lean) does, on average.** Program: [FilterRipple.java](FilterRipple.java), up to 2 minutes a part. All numbers: [filter-results.txt](filter-results.txt).
Expected values were written before the first run, and what was changed later is marked in the program.

**The filter** is a sheet across the way of the ripple, on which one direction of turning is free and the one across it is held. It is a row of wires in which charge moves without cost. That a filter is such a sheet is put in. Its direction has a slope that is a fraction.

**A pulse in ordinary time, where turns are small.** It comes in along 0 degrees:

| Filters | share through | cos^2 | direction through | direction that comes back |
|---|---|---|---|---|
| 18.4 degrees | 0.899 | 0.9 | 18.4 | -71.3 |
| 26.6 | 0.799 | 0.8 | 26.6 | -63.3 |
| 45 | 0.499 | 0.5 | 45.0 | -44.9 |
| 63.4 | 0.200 | 0.2 | 63.4 | -26.5 |
| 0, then 90 | 0.000 | 0 | | |
| 0, then 45, then 90 | 0.250 | 0.25 | 90.0 | |

The two shares add to 1. About 0.0015 of the pulse runs the wrong way from the start, which is why the numbers are a little low. **The part that comes back is along the opposite direction**, which is what the quantum note's filter writes beside *stopped*.

**The same on the fluctuating grid, where turns are not small.** These are sizes and not shares, over the size with no filter. They hold a part that bounces between the filters, so three filters give 0.218 and not 0.5:

| From y to | b = 1.10 | b = 1.50 | small turns, solved exactly |
|---|---|---|---|
| y, at 26.6 degrees | 0.814 +- 0.035 | 0.798 +- 0.033 | 0.800 |
| z, at 26.6 | 0.421 +- 0.031 | 0.424 +- 0.031 | 0.400 |
| y, at 45 | 0.467 +- 0.029 | 0.521 +- 0.022 | 0.500 |
| z, at 45 | 0.538 +- 0.036 | 0.513 +- 0.033 | 0.500 |
| z, at 0 then 90 | 0.005 +- 0.031 | 0.006 +- 0.019 | 0 |
| z, at 0, 45, 90 | 0.184 +- 0.034 | 0.212 +- 0.019 | 0.218 |

All 22 readings at each `b`, taken together, scatter by about what their errors allow. At b = 10 the first run scattered by twice that, and a second one from other starts did not.

**What this is not**

- **Known physics**: a wire grid polarizer. Once the sheet holds one direction still, the rule with cos^2 follows from adding waves, and from energy being the square of a size.
- **Not one light at a time.** Here a pulse splits, and a part goes each way. The quantum note says that exactly one of *passed* and *stopped* occurs (Q4). These runs measure averages and cannot show that. See the next part.

# Does the ripple come in whole pieces?

**Yes: the energy of one wave goes up in equal steps, though nothing in the rule says so.** Programs: [WholeSteps.java](WholeSteps.java), about a minute, and [TwoDetectors.py](TwoDetectors.py), seconds. All numbers: [steps-results.txt](steps-results.txt).
Expected values were written before the first run.

The size of a wave on the grid can be any number. Five questions about it are asked at once (its powers from 0 to 4), and what is left of the answers some ticks later gives the energies the wave can have. Over the first, from ticks 1 and 2:

| b | the first | second | third | fourth |
|---|---|---|---|---|
| 1.10 | 0.514 +- 0.003 | 1.985 +- 0.010 | 2.97 +- 0.08 | 4.4 +- 0.4 |
| 1.50 | 0.504 +- 0.004 | 1.971 +- 0.011 | 3.05 +- 0.07 | 4.3 +- 0.4 |
| 10 | 0.513 +- 0.004 | 2.006 +- 0.016 | 2.96 +- 0.06 | 4.0 +- 0.3 |
| equal steps | 0.512 | 2 | 3 | 4 |

* **The first** is the energy of a wave without mass.
* **The method sees uneven steps when they are there.** For a size held by x^4 in place of x^2 the true steps are 1, 2.33, 3.86, 5.54, and it gives 1, 2.33, 3.91, 5.64.
* **Failed: the same from six boxes**, in place of powers. They gave 0.57, 1.37, 2.64, 4.61 at b = 10. Six boxes are too coarse: for a wave with exactly equal steps they give 0.57, 1.36, 2.58, 4.54.

**Two detectors.** They are waves of links themselves, joined to the two ways out of a filter at 45 degrees. Worked out, not run on the grid:

| how strongly joined, over E | one piece: both go off | a wave with one piece on average: both |
|---|---|---|
| 0.1 | 1.0% | 15.7% |
| 0.05 | 0.25% | 15.5% |
| 0.0125 | 0.016% | 15.5% |

With one piece each goes off in half of the cases. Both go off in a share that vanishes as the detectors are joined more weakly, and that part comes from the joining itself and not from the light. With a wave the two are independent.

**What was put in**

- **That a tick of weight on the grid stands for a tick of ordinary time.** It is the standard reading. Without it the steps are rates of fading and not energies.
- **The squared rule**, for the two detectors, and that a detector has gone off when it holds a piece.
- **One piece to begin with.** A lamp or a laser does not send that.

**What this is not**

- **Known physics**: photons. It checks the setting.
- **Not why one detector goes off and the other does not**, nor which. That both never do follows. That one is seen is still Q4.

# Where the energy is between two charges

**Between two quarks the field keeps its line. Between two electric charges it thins out.** The rule for the links is the same. Program: [EnergyMap.java](EnergyMap.java), 5 minutes for the strong map and a minute and a half for each electric one.
All numbers: [map-results.txt](map-results.txt). Expected values were written before the first run.

![Energy around two held charges, for the strong and the electric force](map.png)

The cosine of every unit square near the two charges is compared with that far from any. Summed over the plane half way between them, out to 4 steps:

| Steps apart | 2 | 4 | 6 |
|---|---|---|---|
| **Strong**, the field along the line | 0.476 +- 0.003 | 0.499 +- 0.007 | 0.536 +- 0.014 |
| **Electric**, the same | 0.0647 +- 0.0005 | 0.0135 +- 0.0008 | 0.0041 +- 0.0006 |
| Strong, all energy | 0.278 +- 0.005 | 0.222 +- 0.008 | 0.230 +- 0.022 |
| Electric, all energy | 0.0500 +- 0.0015 | 0.0095 +- 0.0016 | 0.0014 +- 0.0019 |

* **The strong line does not thin.** From 4 to 6 steps, 0.7 to 1.1 fm, each step of it holds as much as before. That is why the pull does not fade: a longer line costs more in proportion.
* **It has a size: about 0.7 fm across.** A proton is about 1.7. Half way, the field along the line is 1.77 steps from the middle on average at 4 steps apart, and 1.92 at 6. That is 0.32 and 0.35 fm.
* **Check.** At b = 10 the electric map is that of two still charges on the same grid, which is solved exactly. Near the line it is 4% above it. The first correction to the strength gives 2.6%.
* **At b = 1.1** it has about the same shape and is about twice as strong, from the larger charge there.

**What is less sure**

- **The size of all the energy.** It is a small difference of large parts, and a factor of order 1 is left out. With loops 4 ticks long it is 0.15 +- 0.02 at 4 steps, and 0.08 +- 0.06 at 6, which is lost in noise. The lasting pull is 0.16. The field along the line is the same for both lengths of loop.
- **That the line is narrow.** Out to 4 steps the electric field is as wide at 6 steps apart as the strong one. What differs is how much is left. To see the strong line stay narrow takes a longer line, and more room.
- **That it widens slowly.** It grows from 4 to 6 steps, but the cut at 4 steps hides a part.

**Known physics.** The line is called a flux tube. Loops in the middle are made of averaged links, which gives the same mean with less noise and holds only 2 or more steps from a charge. The picture uses plain ones.

# Three ends: do the lines meet?

**Close together, three ends are held as if each two pulled separately. Farther apart, from about 0.6 fm on, the energy starts to grow the way three lines that meet would make it grow.** At the largest
size, 1.0 fm, about half of the full difference is there. Program: [ThreeLines.java](ThreeLines.java), about 2.5 minutes, 120 sets of links at each `b`. All numbers:
[three-lines-results.txt](three-lines-results.txt).

**The test.** If each two of the ends pulled separately, the energy of three would be half the sum of the energies of the three pairs. The excess over that is 0 for separate pulls. For lines that
meet it is K (Y - P/2) far apart: Y is the least length of line joining the three ends, P the way round them. Nothing is fitted, since K is the pull measured above. The share is the excess over
that, for equal sides and loops 2 to 3 steps long in time:

| side in fm | b | share |
|---|---|---|
| 0.17, 0.21, 0.25 | 5.9, 5.8, 5.7 | 0.06, 0.07, 0.08 |
| 0.35, 0.42, 0.51 | 5.9, 5.8, 5.7 | 0.09 +- 0.01, 0.13 +- 0.01, 0.16 +- 0.01 |
| 0.52, 0.63, 0.76 | 5.9, 5.8, 5.7 | 0.14 +- 0.01, 0.21 +- 0.02, 0.27 +- 0.03 |
| 0.70, 0.84, 1.02 | 5.9, 5.8, 5.7 | 0.23 +- 0.02, 0.35 +- 0.02, 0.52 +- 0.09 |

- **One curve in fm.** The three `b` have different steps, and the share depends on the size in fm and not on the number of steps.
- **How fast it grows.** From one size to the next, the excess grows by this part of what lines that meet would add: about 0.5 near 0.6 fm, 0.75 +- 0.11 near 0.74 fm, and 1.3 +- 0.4 near 0.9 fm.
- **Against published values.** The energies of three ends are within 1.5% of those of Takahashi and others [9] at `b` = 5.7 and 5.8, for example 1.522 +- 0.004 against 1.523 +- 0.004. The slow change
  is what Alexandrou, de Forcrand and Jahn [10] report: separate pulls describe equal sides up to about 0.7 fm, and lines that meet the growth beyond.

**What went wrong, and what is weak.**

- **The first run was biased.** [ThreeEnds.java](ThreeEnds.java) joined diagonal ends by an L-shaped path, which made the energy of two ends too high and the excess too low (about 0.1 at every size).
  This showed because the energy of two ends was not one curve in the distance. In the second program it is. Its results are kept in [three-ends-results.txt](three-ends-results.txt).
- **The expectation was wrong in size.** Written before the second run: a share near 0.6 for three steps at `b` = 5.8. It is 0.21. The guess came from published fits, which leave errors as large as
  the excess itself.
- **Longer loops give less, with larger errors.** At `b` = 5.8 and 5.9 the largest two sizes fall by about 1.5 to 2.5 standard errors from 2 to 3 steps to 3 to 4 (0.35 to 0.13 +- 0.09 at worst). So the shares may be
  too high, and the full growth rests on the largest size only.
- **Not yet a proton.** The ends are fixed in place. They have no mass, no spin and no motion, and this is known physics that checks the setting. In the next section they move.

# Three quarks: a map of the joint

**Three held quarks have more field in the middle than three separate pulls would give: about a quarter more at 0.76 fm, and 30 to 40% more at 1.02 fm.** Program: [ThreeMap.java](ThreeMap.java), 4 minutes, and its control one minute. All numbers: [three-map-results.txt](three-map-results.txt).
Expected values were written before the first run, and what was added later is marked in the program.

![Field in the plane of three quarks: measured, from pairs alone, and the difference](three-map.png)

The three pairs are measured at the same places in the same runs, each without the third quark. Half of their sum is what separate pulls give. That is exact where turns are weak. What is left over belongs to all three together. Field in the middle, times b, from loops 3 ticks long:

| Side of the triangle | the pairs | left over, lines start joined in the middle | left over, lines start joined off the plane |
|---|---|---|---|
| 0.76 fm | 0.108 +- 0.002 | 0.030 +- 0.003 | 0.027 +- 0.003 |
| 1.02 fm, next to the middle | 0.088 +- 0.001 | 0.037 +- 0.004 | 0.025 +- 0.004 |
| 0.76 fm, control: weak turns, b = 20 | 0.00033 +- 0.00004 | 0.00003 +- 0.00000 | 0.00000 +- 0.00001 |

* **Why two starts.** The loops have to start with the lines joined somewhere. In the control, joining them in the middle left a little there, where there should be nothing. So the lines were also started at a corner off the plane. That start leaves nothing in the control, and still finds the joint in the middle at b = 5.7.
* **The two starts come together** as the loops get longer, at 0.76 fm: 0.030 and 0.022 from 2 ticks, 0.030 and 0.027 from 3.
* **The middle is stronger than the sides.** At 0.76 fm the pairs alone give the same in both places, 0.108 and 0.111. The three have 0.139 and 0.125.

**Not as expected:** there is more on the sides too, 0.014 and 0.010, where less was expected. So the joint is broad and covers the triangle. It is not a point with the sides empty.

**What is less sure**

- **Three separate arms.** At 1.02 fm the difference looks like a star. The errors there are an eighth of it, and the picture is smoothed.
- **All the energy**, in place of the field along time, gives 0.007 and 0.009, both +- 0.003. That is two to three errors from nothing.
- **Real protons.** These quarks are held still and the links do not feel them.

**Known physics**, seen before in larger runs. In our words: at these distances a proton is between three pulls and a joint, as the energies said (see the part before this one).

# The ends move

**Masses match published ones at the same step, and the proton keeps most of its mass as the mass of its ends goes to zero.** Program: [MovingEnds.java](MovingEnds.java), 47 minutes, 96 sets of links on
12^3 x 24 at `b` = 5.7. All numbers: [moving-ends-results.txt](moving-ends-results.txt), and the data they come from: [moving-ends-data.txt](moving-ends-data.txt). The hop is the Wilson operator of
`AlgebraicPhysics/Doublers.lean`, with one new number, `h`. The links do not feel the ends.

| per step | h = 0.1600 | published [11] | h = 0.1650 | published [11] |
|---|---|---|---|---|
| pion | 0.692 +- 0.003 | 0.689 +- 0.001 | 0.456 +- 0.004 | 0.458 +- 0.002 |
| rho | 0.809 +- 0.004 | 0.804 +- 0.003 | 0.662 +- 0.007 | 0.664 +- 0.005 |
| proton | 1.315 +- 0.006 | 1.304 +- 0.008 | 1.048 +- 0.009 | 1.031 +- 0.013 |
| delta | 1.386 +- 0.008 | 1.380 +- 0.009 | 1.186 +- 0.015 | 1.170 +- 0.017 |

- **What is left.** Three ends with 0.79, 0.49 and 0.21 of mass of their own make a proton of 1.57, 1.32 and 1.05. A straight line to ends without mass gives 0.88. The points bend below that line, and
  published runs with lighter ends give about 0.75.
- **The 959 +- 12 MeV this line gives is luck**, not a result. The published runs give about 830 MeV on the same scale, and our rho is 611 MeV against about 770.
- **The expectation was wrong in one number:** proton/rho without mass of the ends was to be about 1.4, and the straight line gives 1.57 +- 0.03, because our ends are heavy.

# Does the added term make the mass?

**No, but whether the two hops agree to better than a few percent is not decided.** The Wilson hop has a term added to lift 15 copies, and because of it `h` has to be searched for the point where ends have no mass.
[BareHop.java](BareHop.java) leaves the term out (staggered ends): four kinds of end, an exact left-right symmetry at m = 0, and no search. All numbers: [bare-hop-5.70.txt](bare-hop-5.70.txt), 13 minutes, and
[bare-hop-5.93.txt](bare-hop-5.93.txt), 40 minutes, with their data files.

| proton/rho at equal pion/rho | pion/rho | without the term | with it, between values of [11] |
|---|---|---|---|
| b = 5.7 | 0.64, 0.53, 0.42 | 1.568 +- 0.009, 1.551 +- 0.023, 1.489 +- 0.051 | 1.54, 1.48, 1.43 |
| b = 5.93 | 0.80, 0.71, 0.59 | 1.562 +- 0.004, 1.536 +- 0.009, 1.490 +- 0.016 | 1.56, 1.52, 1.45 |

- **Masses per step move together:** at pion/rho 0.59 the rho is 1.8 times larger without the term at 5.7, and 1.4 times at 5.93.
- **The mark set beforehand is not decided.** It was that the gap in the ratio shrinks at the finer step, by more than the errors. For the lightest ends it is about 4% and then 3%.
- **The proton at 5.93 has not settled.** With times 5, 6 and 8 on, it falls (0.931, 0.905, 0.878 at m = 0.02), and the main fit misses the points. The times were fixed beforehand and were not changed.
- **A shortcut that fails.** [ProtonSize.py](ProtonSize.py), a few seconds, takes three points without mass, lines of the least length that cost K each step, and a round trial cloud. It gives a proton
  of about 2,250 to 2,370 MeV and 0.43 to 0.46 fm, against 938 MeV and 0.84 fm. The grid above gives 2.2 sqrt(K), and this gives 5.1 to 5.4. Lines and ends on the grid are spread out, and points and strings are not.
- **Published, for a step of zero and light ends:** 1.25 +- 0.03 without the term [12]. With it, 1.28 +- 0.07 [11] and, from a proton of 878 +- 25 MeV over the measured rho, 1.14 +- 0.03 [13]. Nature: 1.22.

# Sources

1. Lucini and Teper, [SU(N) gauge theories in four dimensions](https://arxiv.org/abs/hep-lat/0103027), tables 2, 7 and 8. In table 7 the row for pairs at b = 2.30 reads 0.617, not 0.602. The pull they
   give there, 0.311, does not fit the 0.369 of [2] at b = 2.3 either, so that row was not used.
2. Teper, [Glueball masses and other physical properties of SU(N) gauge theories](https://arxiv.org/abs/hep-th/9812187), table 10.
3. Lucini, Teper and Wenger, [The high temperature phase transition in SU(N) gauge theories](https://arxiv.org/abs/hep-lat/0307017), tables 4 and 6.
4. Bali, [QCD forces and heavy quark bound states](https://arxiv.org/abs/hep-ph/0001312).
5. HotQCD, [Chiral crossover in QCD at zero and non-zero chemical potentials](https://arxiv.org/abs/1812.08235): 156.5 +- 1.5 MeV.
6. Bali and Schilling, [hep-lat/9208028](https://arxiv.org/abs/hep-lat/9208028), tables 3 and 4. Table 4 gives 1 minus the unit square.
7. Edwards, Heller and Klassen, [hep-lat/9711003](https://arxiv.org/abs/hep-lat/9711003), table 2. Only b = 5.7 is used.
8. Boyd et al., [Thermodynamics of SU(3) lattice gauge theory](https://arxiv.org/abs/hep-lat/9602007), table 2 and abstract.
9. Takahashi, Suganuma, Nemoto and Matsufuru, [Detailed analysis of the three quark potential in SU(3) lattice QCD](https://arxiv.org/abs/hep-lat/0204011), tables 3 to 6.
10. Alexandrou, de Forcrand and Jahn, [The ground state of three quarks](https://arxiv.org/abs/hep-lat/0209062).
11. Butler, Chen, Sexton, Vaccarino and Weingarten, [Hadron masses from the valence approximation to lattice QCD](https://arxiv.org/abs/hep-lat/9405003), tables 5 to 15 and 26.
12. MILC, [Continuum limit of lattice QCD with staggered quarks in the quenched approximation](https://arxiv.org/abs/hep-lat/9805004).
13. CP-PACS, [Quenched light hadron spectrum](https://arxiv.org/abs/hep-lat/9904012), table 2.
14. Arnold, Bunk, Lippert and Schilling, [Compact QED under scrutiny: it's first order](https://arxiv.org/abs/hep-lat/0210010).
15. Cella, Heller, Mitrjushkin and Vicere, [The Coulomb law in the pure gauge U(1) theory on a lattice](https://arxiv.org/abs/hep-lat/9704012), table 1, on a larger grid. The numbers there are `4 pi a`. The columns shift in the text we read, and were matched by the plaquettes of table 2 and the values of table 3.
