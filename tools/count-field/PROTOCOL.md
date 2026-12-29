# Restarting count, fixed probe: protocol and predictions

Written 2026-12-29, before the program existed or anything was run. Changes go under "Changes", with the reason, and nothing
above that heading is edited.

**Question.** A source restarts the count of directions every tick. Does a probe that stays in one place receive a steady
field that falls as 1/r and is nearly the same in every direction?

The count is the one in "Proposal: expansion and gravity from one count" (the doc *Quantum mechanics from the probe's
perspective*): pairs (p, q) of Gaussian integers with no common factor, up to a unit, each placed at
`(x + iy, z) = (2 p q*, |p|^2 - |q|^2)`, at distance `t = |p|^2 + |q|^2` from the source, on tick `t`.

## Setup

- The source restarts every tick, always the same way. After the first pass, a probe therefore receives the same arrivals
  on every tick: the counted points inside it. So the field is **steady by construction**, and the test is about its size and evenness.
- All points up to t = 2000, listed directly. Check: the mediant rule, run separately, gives the same list up to t = 60.
- **Probe**: a ball of radius a, centred at distance r. r = 25, 50, 100, 200, 400, 800, 1600.
  Fixed sizes a = 2, 4, 8, 16, 32 (only where a <= r/2). Growing sizes a = c sqrt(r), c = 1, 2, 4 (same condition).
- **Directions**: 2000 random ones (fixed seed), and four simple ones: (0,0,1), (1,0,0), (0,1,0), (2,2,1)/3.

## Measured, for each size and distance

- Mean arrivals per tick over directions, and its ratio to `k/r` times the volume, with `k = 3/(8 pi G) = 0.1303`, G Catalan's constant.
- Spread: standard deviation over mean, compared with the 1/sqrt(mean) of points thrown at random. Share of probes that get nothing.
- Unevenness across the probe, which a push would come from: the sum over arrivals of their offset from the centre. For `k/r` it should
  be `-k 4 pi a^5 / (15 r^2)`, along r. Reported: the mean along r, and the rms sideways, both divided by the size of that.

## Pass or fail

**Pass**: for some *fixed* probe size, the mean falls as r^-p with p within 0.05 of 1, and the spread stays under 10% out to r = 1600.
**Fail**: for every fixed size the spread grows with distance and passes 10%.

## Predictions

1. The mean over directions goes as 1/r, ratio 1 within a few percent. This follows from known counting.
2. **Fail for every fixed size.** Around a simple direction of tick n there is an empty tube of radius about 2 sqrt(r/n), since
   points near the pole have q = 1 or more, so |2 p q*| is at least about 2 sqrt(r). A fixed probe there ends up with nothing, or
   only the point on the axis itself.
3. A probe that grows as sqrt(r) keeps a spread that does not grow with distance.
4. Unevenness: the 1/r^2 part is swamped by sideways noise for every fixed size at large r.

## Changes
