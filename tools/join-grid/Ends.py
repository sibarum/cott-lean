"""Where the lines of crossed mirrors end when every link has a turn in it (JoinGrid.py has the grid without turns).

The rule, for a grid whose nodes are of two sorts A and B with links only from A to B, and the same turn t in every link:
each B node, by itself, either does nothing or flips ONE of its three joins, each with odds p = cos(t)^2 sin(t)^2.
A flipped join puts an end into the two hexagons beside it, or takes one away.
Why: over all mirrors together the A nodes act like fair coins. A B node with its three ports turned gives them the values v with odds
(cos^(3-w) (-sin)^w + sin^(3-w) cos^w)^2 / 2, where w is how many of v are 1. "Nothing" is w = 0 or 3 and has cos^6 + sin^6 = 1 - 3p, and each single
join has p. Which of w = 0 and 3 it is, is not a fair coin. That changes the lines a little, and moves no end.

Part 1 checks this against every pattern of a small graph. The other parts use it.
Run:  python tools/join-grid/Ends.py        (about half a minute)
"""
import collections, itertools
import numpy as np, networkx as nx
from JoinGrid import SMALL, odds, digits, CROSSED, honeycomb

def p_of(t): return (np.cos(t)*np.sin(t))**2

def node(t):
    c, s = np.cos(t), np.sin(t)
    return {v: (c**(3-sum(v))*(-s)**sum(v) + s**(3-sum(v))*c**sum(v))**2/2 for v in itertools.product((0,1), repeat=3)}

def part1():
    print("PART 1. The rule against every pattern, three nodes joined to three")
    n, edges = SMALL['three to three']; E = len(edges); D = digits(E)
    code = CROSSED[D] @ (1 << np.arange(E))
    rings = [[edges.index((a,x)) for a in A for x in B] for A in itertools.combinations(range(3), 2) for B in itertools.combinations(range(3,6), 2)]
    bits = (np.arange(2**E)[:,None] >> np.arange(E)) & 1
    ends = np.array([bits[:,r].sum(1) % 2 for r in rings]).T @ (1 << np.arange(len(rings)))
    for t in (.1, .3, .6, np.pi/4):
        exact = np.bincount(code, odds(n, edges, t), 2**E); p = p_of(t); N = node(t)
        assert abs(N[0,0,0]+N[1,1,1]-(1-3*p)) < 1e-12 and all(abs(N[v]+N[tuple(1-x for x in v)]-p) < 1e-12 for v in ((1,0,0),(0,1,0),(0,0,1)))
        lines = np.zeros(2**E)
        for a in itertools.product((0,1), repeat=3):
            for v in itertools.product(N, repeat=3):
                lines[sum((a[x] ^ v[y-3][x]) << k for k, (x, y) in enumerate(edges))] += np.prod([N[u] for u in v])/8
        fair = np.zeros(512)                                               # the short rule, for the ends only
        for f in itertools.product((None,0,1,2), repeat=3):
            c = sum((f[y-3] == x) << k for k, (x, y) in enumerate(edges)); fair[ends[c]] += np.prod([p if g is not None else 1-3*p for g in f])
        print(f"  turn {t:.3f}: largest difference, lines {np.abs(exact-lines).max():.1e}, ends {np.abs(np.bincount(ends, exact, 512)-fair).max():.1e}")

class Grid:
    def __init__(self, L):
        self.L = L; n, self.E, self.F = honeycomb(L)
        beside = collections.defaultdict(list)
        for f, es in enumerate(self.F):
            for e in es: beside[e].append(f)
        self.beside = np.array([beside[e] for e in range(len(self.E))])
        at = collections.defaultdict(list)
        for e, (a, b) in enumerate(self.E): at[b].append(e)
        self.B = np.array([at[b] for b in sorted(at)])
        # steps between hexagons that share a join
        wrap = lambda d: (d + L//2) % L - L//2
        self.steps = sorted({tuple(wrap(np.array([g//L-f//L, g%L-f%L]))) for f, g in self.beside} | {tuple(wrap(np.array([f//L-g//L, f%L-g%L]))) for f, g in self.beside})
        assert len(self.steps) == 6
        # distance in joins from hexagon 0 to every other, and the first step of a shortest way
        self.dist = np.full((L, L), -1); self.dist[0,0] = 0; todo = collections.deque([(0,0)])
        while todo:
            i, j = todo.popleft()
            for a, b in self.steps:
                q = ((i+a) % L, (j+b) % L)
                if self.dist[q] < 0: self.dist[q] = self.dist[i,j]+1; todo.append(q)
    def flips(self, p, rng):
        r = rng.random(len(self.B)); k = np.where(r < 3*p, (r/p).astype(int), -1); hit = k >= 0
        return self.B[hit, k[hit]]
    def ends(self, flips): return np.bincount(self.beside[flips].ravel(), minlength=self.L**2) % 2
    def d(self, f, g): L = self.L; return self.dist[(g//L-f//L) % L, (g%L-f%L) % L]
    def seams(self, f, g):
        """Crossings of the two seams of the doughnut on the step from f to its neighbour g."""
        L = self.L; di, dj = g//L-f//L, g%L-f%L
        return np.array([abs(di) > 1, abs(dj) > 1], int)
    def way(self, f, g):
        """Seam crossings on a shortest way from f to g."""
        L = self.L; s = np.zeros(2, int)
        while f != g:
            for a, b in self.steps:
                h = ((f//L+a) % L)*L + (f%L+b) % L
                if self.d(h, g) == self.d(f, g)-1: s += self.seams(f, h); f = h; break
        return s
    def partners(self, where):
        """Pair the ends up so that the total length of the lines is least."""
        G = nx.Graph()
        D = self.dist[(where[:,None]//self.L-where[None]//self.L) % self.L, (where[:,None]%self.L-where[None]%self.L) % self.L]
        near = np.argsort(D, axis=1, kind='stable')[:, 1:13]
        for i, row in enumerate(near):
            for j in row: G.add_edge(i, int(j), weight=-int(D[i,j]))
        M = nx.max_weight_matching(G, maxcardinality=True)
        if 2*len(M) < len(where):
            for i, j in itertools.combinations(range(len(where)), 2): G.add_edge(i, j, weight=-int(D[i,j]))
            M = nx.max_weight_matching(G, maxcardinality=True)
        return [(where[i], where[j]) for i, j in M]

def part2(rng):
    print("\nPART 2. Where the ends are, 100 by 100 hexagons")
    g = Grid(100); L = g.L
    print("  turn    p       hexagons with an end      ends alike beyond chance, by distance 1..5")
    for t in (.05, .1, .2, .3, .5, np.pi/4):
        p = p_of(t); dens, corr = [], np.zeros(6)
        for _ in range(20):
            x = g.ends(g.flips(p, rng)); assert x.sum() % 2 == 0
            dens.append(x.mean()); y = (x-x.mean()).reshape(L, L)
            ac = np.fft.ifft2(np.abs(np.fft.fft2(y))**2).real/L**2
            corr += np.array([ac[g.dist == k].mean() for k in range(6)])/20
        print(f"  {t:.3f}  {p:.4f}   {np.mean(dens):.4f} (rule {(1-(1-4*p)**3)/2:.4f})        " + " ".join(f"{c/corr[0]:+.4f}" for c in corr[1:]))

def part3(rng):
    print("\nPART 3. Partners: ends paired so that the lines are shortest, 24 by 24 hexagons")
    g = Grid(24)
    for t in (.1, .2, .3):
        c = collections.Counter()
        for _ in range(12):
            w = np.flatnonzero(g.ends(g.flips(p_of(t), rng)))
            c.update(int(g.d(a, b)) for a, b in g.partners(w))
        tot = sum(c.values()); print(f"  turn {t}: partners at distance " + ", ".join(f"{k}: {c[k]/tot:.3f}" for k in sorted(c)[:6]))

SIZES = (6, 12, 18)
def part4(rng):
    print("\nPART 4. Can the two sides still be told apart across the whole grid, from the ends alone?")
    print("  Share of runs in which the shortest lines go round the doughnut another way than the real ones (0.75 = no idea)")
    print("  turn     " + "".join(f"{f'{L} by {L}':>12s}" for L in SIZES))
    grids = [(Grid(L), runs) for L, runs in zip(SIZES, (1000, 600, 300))]
    for t in (.15, .20, .23, .26, .30, .40, np.pi/4):
        out = []
        for g, runs in grids:
            bad = 0
            for _ in range(runs):
                fl = g.flips(p_of(t), rng); s = sum((g.seams(*g.beside[e]) for e in fl), np.zeros(2, int))
                w = np.flatnonzero(g.ends(fl))
                if len(w): s = s + sum(g.way(a, b) for a, b in g.partners(w))
                bad += (s % 2).any()
            out.append(bad/runs)
        print(f"  {t:.3f}    " + "".join(f"{x:12.3f}" for x in out) + f"     (p = {p_of(t):.3f})")

def part5(rng):
    print("\nPART 5. Two routes for something of the mirror kind: each crossed join on a route gives -1")
    g = Grid(40); L = g.L; ok = 0; n = 0; both = collections.Counter()
    for _ in range(300):
        side = rng.integers(0, 2, 2*L*L); crossed = side[g.E[:,0]] ^ side[g.E[:,1]]
        fl = g.flips(p_of(.2), rng); np.bitwise_xor.at(crossed, fl, 1); x = g.ends(fl)
        i0, j0, h, w = rng.integers(0, L), rng.integers(0, L), rng.integers(1, 9), rng.integers(1, 9)
        inside = [((i0+i) % L)*L + (j0+j) % L for i in range(h) for j in range(w)]
        # the joins on the rim of the patch: beside one hexagon inside and one outside. Together they are route one and route two.
        c = collections.Counter(e for f in inside for e in g.F[f]); rim = [e for e, k in c.items() if k == 1]
        sign = crossed[rim].sum() % 2; ends = x[inside].sum()
        ok += sign == ends % 2; n += 1; both[int(sign)] += 1
    print(f"  the routes differ by -1 exactly when an odd number of ends lies between them: {ok} of {n} runs ({both[1]} with -1), whatever the lines do")

if __name__ == '__main__':
    rng = np.random.default_rng(11); part1(); part2(rng); part3(rng); part4(rng); part5(rng)
