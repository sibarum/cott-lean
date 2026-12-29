# A lump of sources: protocol and predictions

Written 2026-12-29, before the program existed or anything was run. Changes go under "Changes", with the reason, and nothing
above that heading is edited. The single source is in [PROTOCOL.md](PROTOCOL.md) and failed.

**Question.** If every atom of a lump has its own independent orientation, does a fixed probe get an even 1/r field?

## Setup

- An atom is the source of the first test: the same count, restarted every tick. N = 1, 10, 100, 1000 atoms at random places in a ball.
- Three lumps: **turned**, radius 10, each atom turned by its own random rotation; **lined up**, radius 10, the same places and no turning; **lined up, wide**,
  radius 40. Three random lumps of each kind.
- Probes: balls of radius 8, 16 and 32, at r = 100, 200, 400, 800, 1600 from the middle of the lump, in 500 random directions.
- Measured: arrivals per tick, their ratio to N k/r times the volume (k = 0.1303), the spread over directions, and the unevenness across the
  probe (the push), whose noise is compared with the push of N k/r. Averaged over the three lumps.

## Pass or fail

**Pass**: with 1000 turned atoms, some fixed probe size has a spread under 10% at every distance out to r = 1600, with the mean falling as r^-p, p within 0.05 of 1.
**And** the spread falls as 1/sqrt(N) from N = 1 to 1000, within 20%, so that more atoms keep helping.
**Fail**: the spread levels off as N grows.

## Predictions

1. **Turned: pass.** Atoms are independent, so the spread is that of one atom over sqrt(N): at r = 1600 about 0.076, 0.026 and 0.008 for radius 8, 16 and 32.
2. **Lined up, radius 10: levels off** at large r. The tubes there have radius 2 sqrt(r) = 80 at r = 1600, much wider than the lump. The wide lump does better but also levels off.
3. **No fixed N is enough for ever.** One atom's spread grows as sqrt(r), so N has to grow in proportion to r to keep the same evenness.
4. The push needs far more atoms than the field: one atom's noise at radius 32 and r = 1600 is about 30 times the push, so 1000 atoms leave it about as large as the push.

## Changes
