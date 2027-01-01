"""Does it matter when light crosses a graph that is still growing? And what if it has many routes, not two?

Graph, loop and marks as in OnlyMirror.py, no turn in any link unless said. Ports hold real numbers, and odds are squares.
Part 1: the joins close one at a time. The light goes round the loop when k of the six have closed. Then the rest close.
Part 2: the crossed mirror's sign is set by the mirrors in the ways. How are those spread?
Part 3: a hexagon grid that light crosses in one direction, by every route between two places. Any two routes agree, except for the links that only one of them takes.
Run:  python -B tools/join-grid/Growing.py       (a few seconds)
"""
import itertools
from math import comb
import numpy as np
from JoinGrid import W
from Crossing import nodes, on, ways, E, BELL
from Passing import walk
from OnlyMirror import K, D
Z, X, Y = W[2], W[1], W[3]

def crossing_at(k, order, mark, v, w, loop):
    """For every pattern of ways: how well the two routes agree, times the odds of the pattern. The first k joins in the order have closed when the light comes."""
    closed = order[:k]; u = v; one = (np.einsum('ab,cd,kbd->kac', mark, mark, BELL)*BELL).sum((1,2))
    for e in loop:
        if e not in closed: u = on(on(u, mark, 2*e), mark, 2*e+1)
    c = (w*ways(u)).ravel()
    for e in loop:
        if e in closed: c = c*one[D[e]]
    return c

def pairs(n, g):
    """Two walkers that start together and go 2n steps left or right, and end where they started. A step is a slanted link and then a straight one. Every link that only one of them takes counts g.
    Gives the sum over all pairs of routes, divided by the number of pairs."""
    m = 2*n; size = 2*m+1; A = np.zeros((size, size)); A[m, m] = 1; g2 = g*g; same = np.eye(size, dtype=bool)
    for _ in range(m):
        d = np.where(same, A, 0); o = A-d; B = np.zeros_like(A)
        for s, t in itertools.product((-1, 1), repeat=2):
            B += np.roll(d, (s, t), (0, 1))*(1 if s == t else g2) + np.roll(o, (s, t), (0, 1))*g2
        A = np.where(same, B, B*g2)
    return A[m, m]/comb(m, n)**2

def signs(n, rng, runs):
    """Sum over all routes with a random sign on every link, for many grids."""
    m = 2*n; a = np.zeros((runs, 2*m+1)); a[:, m] = 1; r = lambda: rng.choice((-1., 1.), (runs, 2*m+1))
    for _ in range(m): a = (np.roll(a*r(), 1, 1)+np.roll(a*r(), -1, 1))*r()
    return a[:, m]

if __name__ == '__main__':
    rng = np.random.default_rng(1); v = nodes(); w = ways(v); p = w.ravel()**2; loop = sorted({x//2 for x, _ in walk()})
    print("PART 1. Joins closed when the light comes: 0 to 6. First the average, then the average size once the ways are known")
    for name, mark in (("mirror", Z), ("crossed mirror", X), ("opposite", Y), ("axis 10 degrees off", K(np.radians(10))), ("axis 35 degrees off", K(np.radians(35)))):
        same = True; rows = []
        for order in [list(range(E))]+[list(rng.permutation(E)) for _ in range(3)]:
            cs = [crossing_at(k, order, mark, v, w, loop) for k in range(E+1)]; same &= all(np.allclose(c, cs[0]) for c in cs); rows.append(cs)
        cs = rows[0]; print(f"  {name:20s} average {' '.join(f'{c.sum():.3f}' for c in cs)}   known {' '.join(f'{abs(c).sum():.3f}' for c in cs)}   the same for every pattern at every stage, in 4 orders: {same}")
    print("\nPART 2. Mirrors in the ways, for each set of the six joins: is their number odd as often as even?")
    sg = np.array([1, -1, 1, -1]); mir = (np.einsum('ab,cd,kbd->kac', X, X, BELL)*BELL).sum((1,2)); r = {}
    for S in itertools.chain.from_iterable(itertools.combinations(range(E), k) for k in range(1, E+1)):
        r.setdefault(round(float((p*np.prod([mir[D[e]] for e in S], axis=0)).sum()), 6), []).append(len(S))
    print("  average sign -> sizes of the sets:", {k: sorted(x) if len(x) < 5 else f"{len(x)} sets" for k, x in r.items()})
    print("\nPART 3. Strength of the sum over all routes, as a share of what it is when all agree")
    print("  steps     routes        mirror       mirror, 0.06% of links an eighth   crossed mirror   1/routes    crossed, 20000 random grids")
    for n in (1, 2, 3, 5, 10, 20, 50):
        N = comb(2*n, n); t = f"{(signs(n, rng, 20000)**2).mean()/N**2:.2e}" if n <= 10 else "-"
        print(f"  {2*n:5d}  {N:10.3g}     {pairs(n, 1.):.3f}        {pairs(n, 1-.0006):.3f}                              {pairs(n, 0.):.2e}         {1/N:.2e}    {t}")
    print("  An atom whose light has all these routes, with equal pulls: share left when mirror light has let 99% go, 20000 grids")
    for n in (1, 2, 3, 5, 10): print(f"    {comb(2*n, n):7d} routes: mirror 0.010, crossed mirror {(.01**((signs(n, rng, 20000)/comb(2*n, n))**2)).mean():.3f}")
