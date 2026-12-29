# Two atoms on one link

**One link, stepped the same way over and over, gives each atom an inverse-square pull toward the other**, if a step takes the two distances in ticks. No pull is put in.
**It fails for lumps**: nothing here makes the pull of N atoms N times that of one.

The link is a pair of Gaussian integers `u = (p, q)`, as A sees B: its place is `(2 p q*, |p|^2 - |q|^2)`, its distance `r = |p|^2 + |q|^2`. B sees A as `(-q*, p*)`, turned by
B's own turn. A step adds the same pair `w` each time. Program: [TwoAtoms.java](TwoAtoms.java), about a second. All numbers: [results.txt](results.txt).

## Results

1. **There and back is minus the pair**, whatever the two atoms' turns. The place comes back as it was. So every link between two atoms has a loop that is off by the hidden half turn.
2. **Neither end is special.** B sees A in the opposite place, and a step seen by A is one step seen by B.
3. **The pull.** Let a step take `2 r` ticks, which is the sum of the two distances when they are nearly alike. With `m = |w|^2 / 2`, and no part of the step along the shared turn, the
   acceleration is `-m / r^2` toward the other atom, exactly, wherever the link is and whichever way it steps (104 pairs of neighbours, to rounding).
   The speed is that of a fall from rest far away, `v^2 = 2 m / r`.
4. **Steps along the shared turn** by `s`, a whole number, add two terms, also exact (7285 pairs): `s^2 / r^3` outward, and `s (place x velocity) / r^3`
   sideways. That is the force of a magnetic charge `s` on an electric one.
5. **Whole ticks.** With `s = 0`, twice the area swept in a step is the total of ticks less `|w|^2`. With `s` not `0` equal areas fail.

## What fails

If each of N atoms gives a step of its own and the steps add, `m` does not add. With independent orientations its *average* is N times one atom's, but it varies by 70% from
lump to lump, however large N is. Lined up, it is N^2 times. Gravity needs N.

## Known and assumed

- Known: this is the Kustaanheimo-Stiefel map, and with `s` the MIC-Kepler problem. The results check the setting rather than discover anything. What is ours is reading the link as a relation with
  two ends, and `w` as a step of the count.
- **Assumed:** that a step takes `2 r` ticks, and that the same step is repeated.
- Only the path that just escapes comes out. No bound orbits.
- The sign of the sideways term was wrong in the first version. It is one choice of handedness for all cases, and was corrected after seeing that run.
