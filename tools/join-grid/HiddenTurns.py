"""Can a turn in one link of a joined grid be found from outside, and do two of them affect each other?

Nodes, links and the number of a grid are as in WholeGrids.py: one side per node, and the number is a sum over the sides. Some ports stay open, and a probe there sees one entry per pattern of sides.
Part 1: small grids with open ports. One turn on each link in turn, then pairs. What do the open ports show?
Part 2: a line of eighths right across a grid, which splits it in two.
Part 3: many grids at once. With the shares of AllLinks.py, are two eighths near each other more often than chance?
Run:  python tools/join-grid/HiddenTurns.py       (under a minute)
"""
import itertools, math
import numpy as np
from numba import njit
from JoinGrid import W, honeycomb, SMALL
from WholeGrids import SHARE, near_of

def turn(t): return np.array([[np.cos(t), -np.sin(t)], [np.sin(t), np.cos(t)]])

def seen(n, edges, M, ports):
    """One entry for each pattern of sides at the nodes that have an open port."""
    out = np.zeros((2,)*len(ports))
    S = np.array(list(itertools.product((0,1), repeat=n))); a = np.ones(len(S))
    for (u, v), m in zip(edges, M): a = a*m[S[:,u], S[:,v]]
    np.add.at(out, tuple(S[:,p] for p in ports), a)
    return out

def patch():
    """Three hexagons round one node, 13 nodes; the outer ports are open."""
    pos = {}; edges = []
    mid = (0., 0.); dirs = [np.array([math.cos(a), math.sin(a)]) for a in (math.pi/2, math.pi/2+2*math.pi/3, math.pi/2+4*math.pi/3)]
    key = lambda p: (round(float(p[0]), 3)+0., round(float(p[1]), 3)+0.)
    cells = [-d for d in dirs]
    for c in cells:
        q = [c + np.array([math.cos(math.pi/2+k*math.pi/3), math.sin(math.pi/2+k*math.pi/3)]) for k in range(6)]
        for k in range(6):
            a, b = key(q[k]), key(q[(k+1) % 6]); a, b = (pos.setdefault(x, len(pos)) for x in (a, b))
            if (a, b) not in edges and (b, a) not in edges: edges.append((a, b))
    deg = np.bincount(np.array(edges).ravel()); return len(pos), edges, [v for v in range(len(pos)) if deg[v] == 2]

def still_joined(n, edges, off):
    g = list(range(n))
    def f(x):
        while g[x] != x: x = g[x]
        return x
    for e, (a, b) in enumerate(edges):
        if e not in off: g[f(a)] = f(b)
    return len({f(x) for x in range(n)}) == 1

def part1():
    print("PART 1. Turns in a patch of three hexagons, the other links the four ways at random, no loop of theirs open")
    n, edges, ports = patch(); E = len(edges); rng = np.random.default_rng(2)
    print(f"  {n} nodes, {E} links, {len(ports)} open ports")
    def fill():
        side = rng.integers(0, 2, n); return [W[(side[a] ^ side[b]) + 2*rng.integers(0, 2)] for a, b in edges], side
    for t in (math.pi/4, .3):
        for k in (1, 2, 3):
            kinds, bad, hid = set(), 0, 0
            sets = [T for T in itertools.combinations(range(E), k)]
            if len(sets) > 120: sets = [sets[i] for i in rng.choice(len(sets), 120, replace=False)]
            for T in sets:
                if not still_joined(n, edges, T): continue
                hid += 1; M, side = fill(); plain = [m.copy() for m in M]
                for e in T: M[e] = turn(rng.choice((-1,1))*t) @ W[rng.integers(0, 4)]
                x = seen(n, edges, M, ports); flat = np.flatnonzero(abs(x.ravel()) > 1e-12)
                want = sorted([np.ravel_multi_index([(side[p] ^ s) for p in ports], x.shape) for s in (0,1)])
                v = x.ravel()[flat]; bad += not (flat.tolist() == want and abs(abs(v[0])-abs(v[1])) < 1e-12)
                kinds.add((round(float(v[0]**2), 6)))
            print(f"  turn {t:.3f}, {k} of them, {hid} placings: open ports see one number and one sign, nothing else: {bad == 0}; the number squared is one of {sorted(kinds)}")

def part2():
    print("\nPART 2. Eighths on every link between two halves")
    for k in range(1, 7):
        # left half and right half are each joined inside, so each is one node with many ports
        got = set()
        for signs in itertools.product(range(8), repeat=min(k, 4)):
            signs = signs + (0,)*(k-len(signs)); a = np.ones((2, 2))
            for s in signs: a = a*(turn(math.pi/4 if s & 1 else -math.pi/4) @ W[s >> 1])
            sv = np.linalg.svd(a)[1]; got.add((round(float(sv[0]**2+sv[1]**2), 4), "nothing gets across" if sv[1] < 1e-9 else "acts as one eighth" if abs(sv[0]-sv[1]) < 1e-9 else "other"))
        print(f"  {k} links: {got}")

@njit(cache=True)
def sample(a, b, t, near, edges, group, ng, sweeps, warm, seed):
    """Pairs of links, by distance. Given the sides, a link is an eighth with odds (t/2)/(share + t/2), each link on its own."""
    np.random.seed(seed); n = len(near); s = np.zeros(n, np.int64); K = math.log((b+t/2)/(a+t/2)); m = len(edges); x = np.zeros(m); one = 0.; two = np.zeros(ng)
    for q in range(sweeps+warm):
        for v in range(n):
            u = 0
            for j in range(3): u += s[near[v,j]] ^ s[v]
            if np.random.random() < math.exp(K*(3-2*u)): s[v] ^= 1
        if q < warm: continue
        for e in range(m): x[e] = t/2/((b if s[edges[e,0]] ^ s[edges[e,1]] else a)+t/2)
        one += x.mean()
        for e in range(m):
            if x[e] == 0: continue
            for f in range(m): two[group[e, f]] += x[e]*x[f]
    return one/sweeps, two/sweeps

def part3():
    print("\nPART 3. Two eighths in a large grid: how often, against chance (1.00)")
    L = 12; n, E, F = honeycomb(L); near = near_of(n, E); m = len(E)
    D = np.full((m, m), -1); at = [[] for _ in range(n)]
    for e, (a, b) in enumerate(E): at[a].append(e); at[b].append(e)
    for e in range(m):
        D[e, e] = 0; todo = [e]
        for x in todo:
            for v in E[x]:
                for y in at[v]:
                    if D[e, y] < 0: D[e, y] = D[e, x]+1; todo.append(y)
    D = np.minimum(D, 8); cnt = np.bincount(D.ravel())
    for name, sh, t in (("every direction, 16 units", SHARE, .000858), ("whole numbers, 15 units", np.array([.37830,.16825,.29976,.13195]), .021721)):
        r = []
        for seed in range(6):
            one, two = sample(sh[0]+sh[2], sh[1]+sh[3], t, near, E, D, len(cnt), 12000, 2000, seed); r.append(two/cnt/one**2)
        r = np.array(r); print(f"  {name}: " + "  ".join(f"{d} apart {r[:,d].mean():.3f}+-{r[:,d].std()/6**.5:.3f}" for d in range(1, 8)))

if __name__ == '__main__':
    import sys
    for k in sys.argv[1:] or '123': {'1': part1, '2': part2, '3': part3}[k]()
