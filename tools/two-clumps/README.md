# Can two clumps of points hold together and orbit each other?

**Not with attraction alone. With a push at short distance, yes, easily.** Swarms that only attract shed points, spiral in and merge within about four orbits in every case tried. Clumps whose points
also push back when close kept every point for all ten orbits, even when the clumps were close together.

The pass mark and expectations are at the top of [TwoClumps.java](TwoClumps.java), written before each round. About 90 seconds to run. All numbers: [results.txt](results.txt).

**Pass, after 10 orbits:** each clump keeps 90% of its points, its half-size within a factor 1.5, the distance between them within 10%, energy within 1%.

| Clumps | points each | apart | fewest kept | result |
|---|---|---|---|---|
| swarm, attraction only | 32 to 256 | 10 | 6 to 30% | fail |
| swarm, from rest inside | 256 | 10 | 32% | fail |
| swarm, close | 256 | 2.5 | 38% | fail |
| swarm, farther | 128, 256 | 20 | 5%, 6% | fail |
| swarm, farther still | 128 | 30 | 2% | fail |
| points that push back | 64, 128 | 10 | 100% | **pass** |
| points that push back, close | 128 | 4 | 100% | **pass** |

- A swarm is held up by its points' own motion. Passing each other, some always get fast enough to leave.
- More points and more distance delay it: at 20 apart, after two orbits, 256 points keep 92% or more and 128 keep 52%. None of them passed. It was expected that 256 would.
- Not checked: why the swarms spiral in so fast. The likely reason is that escaping points stay near the pair and carry off its energy.

## Put in by hand

- **The push**, `0.5^2 / distance^4` beside the pull. It was added after the first round failed, and nothing here explains it.
- The pull is softened below a distance of 0.1, a tenth of a clump, and the swarm starts from a known balance (Plummer's).
- The clumps that push back were slowed down to rest before they were set in orbit.

Up to 256 points a clump. Real star clusters have far more, and last for many orbits.

## What level this is at: none

**Do not carry the push to any other test.** Its strength and its range, 0.5, were picked to make a clump, and match no known scale.

- That attraction alone does not hold a clump of a few hundred points holds at any scale, since a 1/distance^2 pull has no size of its own.
- What holds real bodies together is electric and quantum, not a push against gravity between their points. The outward `s^2 / distance^3` of [two-atoms](../two-atoms/README.md), set against
  gravity with `s` in units of the reduced Planck constant, balances at the Planck length for Planck masses and at about 3 x 10^22 m for protons. Neither is the size of matter.
- At the level where two bodies orbit each other, a body is one node. That it holds together is an input from the level below, not something to get from gravity.
