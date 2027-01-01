"""
Walls with both spins, in a ring of nodes with hops. Run: python Spins.py > spins-results.txt

Follows Pull.py: the pattern repeats every 3, hops grow with the electrons that share them, and A may be made a little cheaper (`lean`, put in by hand). Now each state can hold two electrons, one of each spin.
A wall has one state in the gap, for each spin. Counted from the walls of one spin, a wall that slips forward has a charge of -2/3, +1/3 or +4/3 with 0, 1 or 2 electrons in that state, and one that slips back has -4/3, -1/3 or +2/3.
With one electron the wall has a spin of 1/2, else none.

Expected, written before the first run:
 1. Alone on a ring that has one node too many or too few, a wall of +1/3 and one of -1/3 stay whole, with their spin. So do -2/3 and +2/3. Walls of +4/3 and -4/3 split into two of +2/3 and two of -2/3, as with one spin.
 2. So walls that slip back come in the two kinds of a quark: +2/3 without spin and -1/3 with a spin of 1/2. Not as in nature, where both have spin.
 3. Two electrons added to a plain ring break into three walls of +2/3 (known, Su and Schrieffer 1981).
 4. A lump like a proton, +2/3 +2/3 -1/3, has the charge and spin of one added electron. I doubt that it lasts: +2/3 and -1/3 that slip back together slip as far as one wall of +1/3 that slips forward. So two walls, +2/3 and +1/3, can do the
    same with one wall less, and should be cheaper.
 5. A lump like a neutron vanishes if its spins cancel. If they do not, something has to stay.
For the sketch: +2/3 +2/3 -1/3 as the cheapest way to hold one added electron. Against it: anything cheaper.
"""
import os
os.environ.update(OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1")
from multiprocessing import Pool
import numpy as np
from Ends import slips
import Pull
from Pull import states, place, hops

SOFT = Pull.SOFT / 2
LEANS = (0., .003, .01)


def settle(job):
    """ups and downs: how many electrons of each spin. Returns energy, hops, electrons per node for each spin, last step."""
    start, lean, up, down, rounds = job; d = start - start.mean(); k = max(up, down); step = 1.

    def share(x, m): y = x[:, :m]; return 2 * (y * np.roll(y, -1, 0)).sum(1)
    for it in range(rounds):
        e, x = states(d, k); new = lean + SOFT * (share(x, up) + share(x, down)); new -= new.mean(); step = np.abs(new - d).max(); d += .9 * (new - d)
        if step < 1e-6: break
    e, x = states(d, k); return e[:up].sum() + e[:down].sum() + ((d - lean) ** 2).sum() / 2 / SOFT, d, (x[:, :up] ** 2).sum(1), (x[:, :down] ** 2).sum(1), step


def near(r, c, reach, soft=2.):
    n = len(r); d = np.abs((np.arange(n) - c + n / 2) % n - n / 2); return (r / (1 + np.exp((d - reach) / soft))).sum()


def walls(out):
    """Slip, charge and spin of each wall. Each node goes to the nearest wall."""
    E, d, u, v, step = out; n = len(d); q = slips(d, 3); i = np.arange(n); a = np.abs(q); top = [j for j in i if a[j] > .02 and a[j] == a[np.arange(j - 6, j + 7) % n].max()]
    if not top: return f"no walls, charge {(u + v).sum() - 2 * n / 3:+.2f}, spin {(u - v).sum() / 2:+.2f}"
    far = np.array([np.abs((i - j + n / 2) % n - n / 2) for j in top]); own = far.argmin(0); smooth = lambda r: np.convolve(np.r_[r[-1], r, r[0]], np.ones(3) / 3, 'valid'); c, s = smooth(u + v - 2 / 3), smooth((u - v) / 2)
    return f"slips {q.sum():+.0f}: " + ", ".join(f"[{q[own == m].sum():+.1f} charge {c[own == m].sum():+.2f} spin {s[own == m].sum():+.2f} at {j}]" for m, j in enumerate(top))


def noise(n, seed): return .02 * np.random.default_rng(seed).normal(size=n)


NAMES = {(1, 0): "+1, spin 1/2 (as up up down)", (0, 0): "0, no spin (as up down down)", (1, -1): "0, spin 1 (as up down down)", (1, 1): "+2, no spin (as up up up)", (1, -2): "-1, spin 3/2 (as down down down)"}
STARTS = {"plain": [], "three back": [(66, -1), (90, -1), (114, -1)], "three forward": [(66, 1), (90, 1), (114, 1)], "one each way": [(78, 1), (102, -1)]}

if __name__ == '__main__':
    shape, _ = Pull.natural(); lone = []
    for n, slip, cases in ((181, 1, ((60, 60), (61, 60), (61, 61))), (179, -1, ((59, 59), (60, 59), (60, 60)))):
        for u, v in cases:
            for name, w in (("one wall", [(n / 2, slip)]), ("two the other way", [(n / 2 - 20, -slip), (n / 2 + 20, -slip)]), ("random", None)): lone.append((n, u, v, name, (.3 * np.random.default_rng(5).normal(size=n) if w is None else hops(shape, place(n, w)) + noise(n, 3), np.zeros(n), u, v, 4000)))
    sets = []
    for l in LEANS:
        for (a, b), name in NAMES.items():
            for s, w in STARTS.items(): sets.append((l, name, s, (hops(shape, np.zeros(180) + place(180, w)) + noise(180, 3), l * np.resize(shape / np.abs(shape).max(), 180), 60 + a, 60 + b, 4000)))
    with Pool(min(12, os.cpu_count())) as pool: got = pool.map(settle, [x[-1] for x in lone] + [x[-1] for x in sets], 1)
    print("1. One wall on a ring of 181 nodes (slips forward) or 179 (slips back). Energies compare within three lines")
    for (n, u, v, name, _), o in zip(lone, got): print(f"   {n} nodes, charge {u + v - 2 * n / 3:+.2f}, start {name:17s}: energy {o[0]:.4f}, last step {o[-1]:.0e}   {walls(o)}")
    low = {}
    for (n, u, v, *_), o in zip(lone, got): low[n, u + v] = min(o[0], low.get((n, u + v), 9e9))
    cell = min(o[0] for (l, name, *_), o in zip(sets, got[len(lone):]) if l == 0 and name == NAMES[0, 0]) / 60
    lots = [("+2/3, +2/3 and -1/3, far apart", 2 * low[179, 120] + low[179, 119] + cell), ("+2/3 and +1/3, far apart", low[179, 120] + low[181, 121] + 60 * cell)]
    print("   With the same 540 nodes and 361 electrons, lean 0: " + "; ".join(f"{s} {E:.4f}" for s, E in lots) + f". Difference {lots[0][1] - lots[1][1]:+.4f}")
    print("\n2. Electrons added to or taken from a ring of 180 nodes. Energies compare within four lines")
    for (l, name, s, _), o in zip(sets, got[len(lone):]): print(f"   lean {l:<6} {name:34s} start {s:14s}: energy {o[0]:.4f}, last step {o[-1]:.0e}   {walls(o)}")
