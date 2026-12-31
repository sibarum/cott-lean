"""
Pieces of a charge, in a ring of nodes with hops. Run: python Ends.py > ends-results.txt     (about half a minute)

The rule is that of Graphene.py: energy times the number at a node is the sum of the numbers at its neighbours, each times the hop to it. No two electrons share a state.
Here the nodes form a ring and the hops follow a pattern that repeats every 2 or every 3 nodes. A wall is where the pattern slips by one node.
All electrons have the same spin, but for part 4. The charge of a wall is the number of electrons near it, less the even share of 1/2 or 1/3 for each node, counted with a soft edge far from it.

Expected, written before the first run. Known physics (Su, Schrieffer and Heeger 1979; Su and Schrieffer 1981):
 1. Every 2, half full: a wall has one state in the middle of the gap and a charge of -1/2 without it and +1/2 with it.
 2. Every 3, a third full: a charge of -1/3 without and +2/3 with one state at the wall. Each electron is whole. The third belongs to the wall.
 3. On a ring of 3 L nodes the slips must add up to nothing: three walls of one kind, or a wall and one that slips back (-1/3 or +1/3 when nothing is in them). That is stands_alone in
    AlgebraicPhysics/Defects.lean. All charges on a ring add up to a whole number.
 4. Nobody has to put the pattern in. Let each hop grow with the electrons that share it, at a cost, with the sum of all hops held fixed. The ring then makes the pattern by itself, every 2 when half full and every 3 when a third full.
    On a ring with one node too many it makes the wall too.
Against the sketch: a charge at a wall that depends on how the wall is made, or walls of thirds that can be alone on a ring of 3 L nodes.
"""
import os
os.environ.update(OPENBLAS_NUM_THREADS="1", MKL_NUM_THREADS="1")
from multiprocessing import Pool
import numpy as np


def solve(t):
    n = len(t); h = np.zeros((n, n)); i = np.arange(n); np.add.at(h, (i, (i + 1) % n), t); np.add.at(h, ((i + 1) % n, i), t); e, x = np.linalg.eigh(-h); return e, x


def pattern(n, every, walls, strong=.35, width=3., rng=None, rough=0.):
    """walls: list of (place, slip). The pattern is a wave of period `every` whose phase slips by one node at each wall, over a few nodes."""
    i = np.arange(n); slip = np.zeros(n)
    for x, s in walls: slip += s * (np.tanh((i - x) / width) + 1) / 2
    t = 1 + strong * np.cos(2 * np.pi * (i - slip) / every)
    return t * (1 + rough * (2 * rng.random(n) - 1)) if rough else t


def charge(density, share, centre, reach, soft=6.):
    n = len(density); d = np.abs((np.arange(n) - centre + n / 2) % n - n / 2); return ((density - share) / (1 + np.exp((d - reach) / soft))).sum() if reach < n else (density - share).sum()


def one_wall(every, rough, seeds):
    L = 120; n = every * L + 1; out = []
    for s in range(seeds):
        e, x = solve(pattern(n, every, [(n / 2, 1)], rng=np.random.default_rng(s), rough=rough))
        out.append([charge((x[:, :k] ** 2).sum(1), 1 / every, n / 2, n / 4) for k in (L, L + 1)] + [e[L - 1], e[L], e[L + 1]])
    return np.array(out)


def part12():
    print("1 and 2. One wall on a ring with one node too many: 241 nodes every 2, 361 nodes every 3")
    print("   every   rough   charge without the state   with it          energies: last full, at the wall or next, after")
    for every in (2, 3):
        for rough, seeds in ((0, 1), (.2, 20)):
            r = one_wall(every, rough, seeds); m, d = r.mean(0), r.std(0)
            print(f"   {every}       {rough:.1f}     {m[0]:+.4f} +- {d[0]:.4f}          {m[1]:+.4f} +- {d[1]:.4f}     {m[2]:+.3f} {m[3]:+.3f} {m[4]:+.3f}")
    print("   The same wall made otherwise, charge without the state: ", end='')
    print(", ".join(f"every {k}, {name} {charge((solve(pattern(k * 120 + 1, k, [(k * 60, 1)], strong=s, width=w))[1][:, :120] ** 2).sum(1), 1 / k, k * 60, k * 30):+.4f}" for k in (2, 3) for name, s, w in (("sharp", .35, .5), ("wide", .35, 8), ("weaker", .25, 3))))


def part3():
    print("\n3. Several walls on rings that repeat every 3, 540 nodes. A ring closes if its pattern does")
    n = 540
    for name, walls in (("one", [(270, 1)]), ("two alike", [(180, 1), (360, 1)]), ("three alike", [(90, 1), (270, 1), (450, 1)]), ("one and one back", [(180, 1), (360, -1)])):
        slip = sum(s for _, s in walls)
        if slip % 3: print(f"   {name:18s} slips {slip}: the pattern does not meet itself, so there is another wall where it closes"); continue
        t = pattern(n, 3, walls); e, x = solve(t); base = n // 3 - max(slip, 0) // 3; gap = e[1:] - e[:-1]; full = [k for k in range(n // 3 - 4, n // 3 + 4) if gap[k - 1] > .15]
        for k in full:
            d = (x[:, :k] ** 2).sum(1); q = [charge(d, 1 / 3, w, 60, 6.) for w, _ in walls]
            print(f"   {name:18s} slips {slip}: {k} electrons, charges " + ", ".join(f"{v:+.4f}" for v in q) + f"   all together {d.sum() - n / 3:+.4f}")


def settle(job):
    """Each hop is 1 plus soft times how much its electrons are shared across it, less the mean of that."""
    n, k, spins, soft, seed = job; r = np.random.default_rng(seed); d = .05 * r.normal(size=n); d -= d.mean()
    for it in range(3000):
        e, x = solve(1 + d); f = x[:, :k]; p = 2 * spins * (f * np.roll(f, -1, 0)).sum(1); new = soft * (p - p.mean()); step = np.abs(new - d).max(); d += .9 * (new - d)
        if step < 1e-7: break
    e, x = solve(1 + d); return spins * e[:k].sum() + (d ** 2).sum() / 2 / soft, d, e, x, step


def slips(d, every):
    """How far the pattern slips at each node, in nodes, seen through a window. Counted from each node itself, so that the ring has no seam."""
    j = np.arange(-2 * every, 2 * every + 1); w = np.hanning(len(j) + 2)[1:-1] * np.exp(-2j * np.pi * j / every); a = sum(w[q] * np.roll(d, -j[q]) for q in range(len(j)))
    return -np.angle(np.roll(a, -1) * a.conj() * np.exp(-2j * np.pi / every)) * every / 2 / np.pi


def part4(pool):
    even = [(120, 60, 2, .3), (120, 40, 3, .6), (120, 40, 3, .8)]; odd = [(181, 90, 2, .3), (181, 60, 3, .6), (181, 60, 3, .8)]
    jobs = [(n, k, 2, soft, s) for n, k, _, soft in even + odd for s in range(6)]; done = pool.map(settle, jobs, 1); best = [min(done[6 * i:6 * i + 6], key=lambda z: z[0]) for i in range(6)]
    print("\n4. Nothing put in: hops that grow with sharing. The best of 6 random starts. Two spins, so each full state holds two")
    print("   nodes  full    soft   repeats every   gap      settled to")
    for (n, k, every, soft), (E, d, e, x, step) in zip(even, best):
        j = np.abs(np.fft.rfft(d))[1:].argmax() + 1; print(f"   {n}    1/{n // k}     {soft:.1f}    {n / j:.3f}          {e[k] - e[k - 1]:.3f}    {step:.0e}")
    print("   One node too many")
    for (n, k, every, soft), (E, d, e, x, step) in zip(odd, best[3:]):
        q = slips(d, every); c = int(np.convolve(np.abs(np.r_[q, q, q]), np.ones(9), 'same')[n:2 * n].argmax()); near = np.abs((np.arange(n) - c + n / 2) % n - n / 2); order = near.argsort(); half = near[order][np.searchsorted(np.cumsum(q[order]) / q.sum(), .8)]
        rho = (x[:, :k] ** 2).sum(1); print(f"   {n} nodes, every {every}, soft {soft}: all slips together {q.sum():+.3f}, 80% of it within {half:.0f} nodes; charge there {charge(rho, 1 / every, c, n / 4, 5.):+.4f} for one spin; "
              f"energies near the gap {np.round(e[k - 2:k + 3], 3)}; settled to {step:.0e}")


if __name__ == '__main__':
    part12(); part3()
    with Pool(min(12, os.cpu_count())) as pool: part4(pool)
