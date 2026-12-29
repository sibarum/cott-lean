# Does a restarting count give a fixed probe a 1/r field?

The follow-up with many sources is [LUMP.md](LUMP.md): atoms with independent orientations do give an even field.

**On average yes, for a single fixed probe no.** Averaged over directions, arrivals fall as 1/r with the predicted strength. But what
one probe gets depends more and more on exactly where it sits as distance grows. No fixed probe size passed the test set beforehand.

The count is the one in "Proposal: expansion and gravity from one count". Setup, pass mark and predictions, written before the
program: [PROTOCOL.md](PROTOCOL.md). All numbers: [results.txt](results.txt). Program: [CountField.java](CountField.java), about two
seconds to run.

## Result

Relative spread of arrivals over 2000 random directions. The pass mark was under 0.10 out to r = 1600.

| Probe radius | r = 100 | 400 | 1600 | falls as r^-p, p | verdict |
|---|---|---|---|---|---|
| 8 | 0.51 | 1.10 | 2.41 | 0.986 +- 0.009 | fail |
| 16 | 0.13 | 0.34 | 0.82 | 0.995 +- 0.004 | fail |
| 32 | 0.03 | 0.09 | 0.26 | 0.996 +- 0.002 | fail |
| 2 sqrt(r) | 0.08 | 0.06 | 0.04 | 1.001 +- 0.001 | even |
| 4 sqrt(r) | 0.02 | 0.016 | 0.011 | 1.000 +- 0.000 | even |

Radii 2 and 4 also fail: at r = 1600 at least 98% of those probes receive nothing. Their fitted p (0.85, 0.89) rests on
few arrivals and mostly on the nearest distances, so it should not be read as a different law.

- **Empty tubes.** Around a simple direction of tick n there is a tube of radius about 2 sqrt(r/n) with no arrivals. At r = 800 a
  probe of radius 32 gets 22 arrivals on average, and none at all at (0,0,1), (1,0,0), (0,1,0) or (2,2,1)/3.
- **Smoother than chance.** Everywhere the count is appreciable, the spread is below that of points thrown at random.
- **Push.** The difference across the probe has the 1/r^2 size and sign of a 1/r field when averaged over directions, wherever it can be
  resolved. For one probe of radius 32 the noise passes the signal at r = 200 and is 30 times it at r = 1600. Even at
  2 sqrt(r) the noise is about twice the signal at r = 1600, and at 4 sqrt(r) it is 0.3 of it. It grows slowly with r in both.
- **The count.** 3/(4G) t^2, with G Catalan's constant, fits to 0.001% at t = 2000 (3,275,262 points). The mediant rule gives
  exactly the directly listed points up to t = 60.

## Predictions

All four held. The first two follow from known counting and from the size of 2pq*, so they check the program rather than discover anything.
That the evenness at sqrt(r) is already this good at these distances was measured.

## Limits

- Steadiness was built in: the source restarts every tick, always the same way. That is an added assumption, not part of the proposal.
- One source, at one point, never turned. [LUMP.md](LUMP.md) tests a lump. **Not tested:** a source that turns between restarts. That might
  average the tubes away. A turn that maps the count to itself does not help, since the tubes stay where they are as a set.
- This is about arrivals only. Nothing here moves the probe, or says that arrivals slow its clock.
