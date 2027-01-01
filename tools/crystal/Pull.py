"""
Walls with a pull between them, in a ring of nodes with hops. Run: python Pull.py > pull-results.txt

Follows Ends.py. The pattern repeats every 3 nodes and can sit in three places, A, B and C. A wall is where one place changes to the next, and it carries a third of a charge. So far A, B and C cost the same.
Here A is made a little cheaper, by an amount put in by hand (`lean`). One spin, a third full. Each hop grows with the electrons that share it, at a cost, and the sum of all hops is held fixed.
A wall is held in its place by holding the hops within a few nodes of it. All other hops settle by themselves.

Expected, written before the first run:
 1. Hold a wall and one that slips back, R nodes apart, with B between them. The energy grows in a straight line with R, and the slope is what B costs more than A for each node, worked out from whole rings of A and B.
    With lean = 0 the energy stops growing once the walls do not touch.
 2. Let three walls alike go from 24 nodes apart. With lean = 0 they stay apart. With a lean they come together into one lump, with a charge of -1 if empty and +1 if two are filled.
 3. Past some R it is cheaper to put A back between the held walls, with a new wall beside each. The line snaps, and each piece has a whole charge. With random starts the ring finds this by itself.
 4. A weak point, seen in advance: three slips of one node are one whole step of the pattern, which is no slip at all. So three walls with one filled (charge 0) can vanish completely. A neutron does not.
Added after the first run, which did not count the walls: part 5 counts them and follows two filled walls and an empty one.
Against the sketch: a line that never snaps, or a third that gets away alone when A is cheaper.
"""
import os
os.environ.update(OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1")
from multiprocessing import Pool
import numpy as np
from scipy.linalg import eigh
from Ends import slips

SOFT = 1.4
HOLD = 3


def states(d, k):
    n = len(d); h = np.zeros((n, n)); i = np.arange(n); t = -(1 + d); h[i, (i + 1) % n] = t; h[(i + 1) % n, i] = t
    return eigh(h, subset_by_index=[0, k - 1], check_finite=False, overwrite_a=True)


def settle(job):
    """Returns energy, hops, electrons per node, last step. Hops marked in `held` keep their start."""
    start, lean, held, k, rounds = job; d = start.copy(); free = ~held; step = 1.
    for it in range(rounds):
        e, x = states(d, k); p = 2 * (x * np.roll(x, -1, 0)).sum(1); new = lean + SOFT * p; new[held] = start[held]; new[free] -= new.sum() / free.sum(); step = np.abs(new - d).max(); d += .9 * (new - d)
        if step < 1e-6: break
    e, x = states(d, k); return e.sum() + ((d - lean) ** 2).sum() / 2 / SOFT, d, (x ** 2).sum(1), step


def natural():
    """The pattern a ring makes by itself: three hops."""
    i = np.arange(90); best = min((settle((s * .2 * np.cos(2 * np.pi * i / 3), np.zeros(90), np.zeros(90, bool), 30, 3000)) for s in (1, -1)), key=lambda z: z[0]); return best[1][:3], best


def place(n, walls, width=2.):
    """How many nodes the pattern has slipped at each hop."""
    i = np.arange(n); return sum(s * (np.tanh((i - x) / width) + 1) / 2 for x, s in walls)


def hops(shape, slip):
    """shape: three hops. A slip that is not whole lies on the wave through them."""
    c = (shape * np.exp(-2j * np.pi * np.arange(3) / 3)).sum() * 2 / 3; i = np.arange(len(slip)); return (c * np.exp(2j * np.pi * (i - slip) / 3)).real


def lump(rho, centre, reach, soft=3.):
    n = len(rho); d = np.abs((np.arange(n) - centre + n / 2) % n - n / 2); return ((rho - 1 / 3) / (1 + np.exp((d - reach) / soft))).sum()


N = 180
LEANS = (0., .003, .01)


def frame(l, shape):
    return l * np.resize(shape / np.abs(shape).max(), N)


def pair(job):
    """Two walls held R apart. Starts: 0 with B between them, 1 with A put back, 2 and up random."""
    l, R, start, shape = job; w = [(90 - R / 2, 1), (90 + R / 2, -1)]; i = np.arange(N); held = np.zeros(N, bool)
    for x, _ in w: held |= np.abs(i - x) <= HOLD
    s = hops(shape, place(N, w))
    if start: s = np.where(held, s, np.resize(shape, N) if start == 1 else .3 * np.random.default_rng(start).normal(size=N))
    E, d, rho, step = settle((s, frame(l, shape), held, N // 3, 1500)); return E, lump(rho, w[0][0], R / 2), lump(rho, w[1][0], R / 2), step


def three(job):
    """Three walls alike, let go. Or A everywhere with the same number of electrons."""
    l, apart, extra, shape = job; w = [(90 + apart * j, 1) for j in (-1, 0, 1)]; s = hops(shape, place(N, w)) if apart else np.resize(shape, N)
    return settle((s, frame(l, shape), np.zeros(N, bool), N // 3 + extra, 4000))


def walls(d, rho):
    """Where the pattern slips, by how much, and the charge near it."""
    q = slips(d, 3); i = np.arange(N); top = [j for j in i if abs(q[j]) > .02 and abs(q[j]) == np.abs(q[(np.arange(j - 6, j + 7)) % N]).max()]
    return f"slips together {q.sum():+.2f}; " + (", ".join(f"at {j}: slip {q[np.arange(j - 7, j + 8) % N].sum():+.2f}, charge {lump(rho, j, 12, 2.):+.2f}" for j in top) or "no walls")


def follow(job):
    rounds, shape = job; return settle((hops(shape, place(N, [(66, 1), (90, 1), (114, 1)])), np.zeros(N), np.zeros(N, bool), N // 3 + 1, rounds))


def size(rho, whole):
    """Charge per three nodes, its middle and its spread, for a lump of whole charge."""
    q = np.convolve(np.r_[rho[-1], rho, rho[0]] - 1 / 3, np.ones(3) / 3, 'valid'); i = np.arange(N); c = (q * i).sum() / whole; near = np.abs(i - c) < 60; return c, np.sqrt(max(0, (q * (i - c) ** 2)[near].sum() / whole))


if __name__ == '__main__':
    shape, _ = natural(); far = (6, 12, 18, 24, 36, 48, 60); i = np.arange(N); print("The pattern a ring makes by itself, three hops:", np.round(1 + shape, 3))
    with Pool(min(12, os.cpu_count())) as pool:
        base = {l: settle((np.resize(shape, N), frame(l, shape), np.zeros(N, bool), N // 3, 3000)) for l in LEANS}; other = {l: settle((hops(shape, np.ones(N)), frame(l, shape), np.zeros(N, bool), N // 3, 3000)) for l in LEANS}
        jobs = [(l, R, s, shape) for l in LEANS for R in far for s in (0, 1)]; done = dict(zip([j[:3] for j in jobs], pool.map(pair, jobs, 1)))
        luck = [(l, 60, s, shape) for l in LEANS for s in range(2, 14)]; rnd = pool.map(pair, luck, 1)
        cases = [(l, a, x, shape) for l in LEANS for x in (-1, 0, 1) for a in (24, 0)]; free = pool.map(three, cases, 1)
        after = (1, 10, 100, 1000, 4000); path = pool.map(follow, [(a, shape) for a in after], 1)
    print("\n1 and 3. A wall and one that slips back, held R nodes apart. Energy above the ring without walls, in hops, and charge at the two walls")
    for l in LEANS:
        slope = (other[l][0] - base[l][0]) / N; print(f"   lean {l}: B costs {slope:.5f} a node more than A"); last = None
        for R in far:
            a, b = done[l, R, 0], done[l, R, 1]; E0 = base[l][0]; same = abs(a[0] - b[0]) < 1e-4
            print(f"      R {R:2d}   B between {a[0] - E0:.4f}  ({a[1]:+.3f}, {a[2]:+.3f})" + (f"  slope {(a[0] - last[0]) / (R - last[1]):.5f}" if last else "               ") + ("   A put back: closes up to the same" if same else f"   A put back {b[0] - E0:.4f}  ({b[1]:+.3f}, {b[2]:+.3f})") + f"   lowest: {'B between' if same or a[0] < b[0] else 'snapped'}"); last = (a[0], R)
    print("   Largest last step", f"{max(v[3] for v in done.values()):.0e}"); print("   12 random starts at R = 60: how many end with the line, snapped, or as something dearer")
    for m, l in enumerate(LEANS):
        E = np.array([r[0] for r in rnd[12 * m:12 * m + 12]]); a, b = done[l, 60, 0][0], done[l, 60, 1][0]; print(f"      lean {l}: line {(abs(E - a) < 2e-3).sum()}, snapped {(abs(E - b) < 2e-3).sum()}, dearer {((E > max(a, b) + 2e-3)).sum()}, lower than both {(E < min(a, b) - 2e-3).sum()}   energies {np.sort(E - base[l][0]).round(3)}")
    print("\n2 and 4. Three walls alike, 24 nodes apart, let go. Energy above the full ring without walls. It includes the electron that was added or taken out, so compare it only within one pair of lines")
    for (l, a, x, _), (E, d, rho, step) in zip(cases, free):
        name = "three walls" if a else "A, no walls"; q = (rho - 1 / 3).sum(); diff = d - np.resize(base[l][1][:3], N); rough = np.abs(diff).max()
        print(f"   lean {l:<6} electrons {x:+d}  start {name}: energy {E - base[l][0]:+.4f}, charge {q:+.3f}, " + (f"spread of charge {size(rho, q)[1]:5.1f} nodes, " if abs(q) > .5 else "") + f"largest change in a hop {rough:.3f}, at the three places " + ", ".join(f"{lump(rho, 90 + 24 * j, 12, 2.):+.3f}" for j in (-1, 0, 1)) + f"   last step {step:.0e}")
    print("\n5. The walls in the lumps above, counted. Lumps closer than about 14 nodes are seen as one")
    for (l, a, x, _), (E, d, rho, step) in zip(cases, free): print(f"   lean {l:<6} electrons {x:+d}  start {'three walls' if a else 'A, no walls'}: {walls(d, rho)}")
    print("   Three walls with two filled, lean 0, after this many rounds of settling")
    for a, (E, d, rho, step) in zip(after, path): print(f"      {a:4d}: energy {E - base[0.][0]:+.4f}   {walls(d, rho)}")
