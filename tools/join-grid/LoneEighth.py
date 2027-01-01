"""One link with a turn in a graph of joins that close freely. Do the ways in which they close say where it is, and does a decay feel it?

Nodes, links and ways are as in JoinGrid.py. All links hold nothing but one, which holds a turn.
Part 1: every pattern of ways on small graphs, and what it says about the place of the turn.
Part 2: something of the mirror kind takes two routes. Which sign is between them, if it goes through the links themselves, and if it goes by the ways that were left?
Part 3: a decay with those two routes.
Run:  python -B tools/join-grid/LoneEighth.py       (about 20 seconds)
"""
import itertools, collections
import numpy as np
from JoinGrid import W, SMALL, CROSSED, MIRROR, digits

PRISM = SMALL['prism']
GRAPHS = {'all four joined': SMALL['all four joined'], 'three to three': SMALL['three to three'], 'prism': PRISM}
def R(t): return np.array([[np.cos(t), -np.sin(t)], [np.sin(t), np.cos(t)]])

def amps(n, edges, held):
    """The number for every pattern of ways. held[e] is what link e holds."""
    S = np.array(list(itertools.product((0,1), repeat=n))); a = np.ones((1, len(S)))
    for (u, v), h in zip(edges, held):
        m = W @ h; a = (a[:, None, :]*m[None][:, :, S[:,u], S[:,v]]).reshape(-1, len(S))
    return a.sum(1)

def loops(n, edges):
    """All simple loops, as sets of links."""
    out = []
    E = len(edges)
    for bits in range(1, 2**E):
        L = [e for e in range(E) if bits >> e & 1]; deg = collections.Counter(v for e in L for v in edges[e])
        if any(d != 2 for d in deg.values()): continue
        g = {v: v for v in deg}
        def f(x):
            while g[x] != x: x = g[x]
            return x
        for e in L: g[f(edges[e][0])] = f(edges[e][1])
        if len({f(v) for v in deg}) == 1: out.append(L)
    return out

def part1():
    print("PART 1. One turn, all joins close freely, every pattern")
    for name, (n, edges) in GRAPHS.items():
        E = len(edges); C = CROSSED[digits(E)]; mir = MIRROR[digits(E)].sum(1) % 2; LO = loops(n, edges)
        odd = np.array([C[:, L].sum(1) % 2 for L in LO]).T.astype(bool)                     # which loops do not cancel
        uses = np.array([[e in L for L in LO] for e in range(E)])
        for t in (np.pi/4, .3):
            clean, right, quiet = [], True, []
            for e in range(E):
                held = [np.eye(2)]*E; held[e] = R(t); p = amps(n, edges, held)**2; p /= p.sum(); on = p > 1e-12
                none = ~odd.any(1); clean.append(p[none].sum()); quiet.append(np.where(none, p/np.cos(t)**2, 0))
                marked = on & ~none
                right &= all((uses == odd[i]).all(1).nonzero()[0].tolist() == [e] for i in np.flatnonzero(marked)) and bool(mir[marked].all()) and not mir[on & none].any()
            same = max(abs(q-quiet[0]).max() for q in quiet)
            print(f"  {name:16s} turn {t:.3f}: no mark left {min(clean):.4f}..{max(clean):.4f} (cos^2 = {np.cos(t)**2:.4f}); else the open loops are those through the turned link and no other link fits: {right}; without a mark the place makes no difference: {same < 1e-12}")

def part2():
    print("\nPART 2. A mirror goes from node 0 to another node by two routes. Sign between the routes")
    Z = W[2]
    for name, (n, edges) in GRAPHS.items():
        E = len(edges); D = digits(E); C = CROSSED[D]; LO = loops(n, edges)
        for t in (np.pi/4, .3):
            through, by = set(), collections.defaultdict(list)
            for e in range(E):
                held = [np.eye(2)]*E; held[e] = R(t); a = amps(n, edges, held); p = a**2/(a**2).sum(); on = p > 1e-12
                flipped = list(held); flipped[e] = R(-t); b = amps(n, edges, flipped)
                for L in LO:
                    s = 1-2*(C[:, L].sum(1) % 2)                                            # by the ways alone
                    # through the links: a mirror passes W R(t) as (sign of W) W R(-t)
                    q = s*(b if e in L else a)/np.where(on, a, 1); through |= set(np.round(q[on], 9).tolist())
                    by[e in L].append(p @ s)
            print(f"  {name:16s} turn {t:.3f}: through the links {through}; by the ways, average sign if the turned link is on a route {np.mean(by[True]):+.4f} (spread {np.ptp(by[True]):.0e}), if not {np.mean(by[False]):+.4f};  cos 2t = {np.cos(2*t):+.4f}")

def part3():
    print("\nPART 3. Share of atoms left. Each tick the light leaves by two routes, with pulls a and b, and a fresh record")
    a, b = .05, .04; t = np.pi/4; ticks = (0, 100, 200, 400, 800, 1600)
    plus, minus = [[(1-(a+s*b)**2)**k for k in ticks] for s in (1, -1)]
    c = np.cos(t)**2; rng = np.random.default_rng(4); N = 200000
    row = lambda x: "  ".join(f"{v:.3f}" for v in x)
    print("  ticks                                    " + "  ".join(f"{k:5d}" for k in ticks))
    print("  eighth not on a route                    ", row(plus))
    print("  on a route, ways read, no mark           ", row(plus))
    print("  on a route, ways read, mark              ", row(minus))
    mix = np.array(plus)*c+np.array(minus)*(1-c); print("  on a route, ways left but not read       ", row(mix))
    s = np.where(rng.random(N) < c, 1, -1); alive = rng.geometric((a+s*b)**2); print("  the same, drawn atom by atom             ", row([(alive > k).mean() for k in ticks]))
    print("  on a route, joins closing anew each tick ", row([(1-c*(a+b)**2-(1-c)*(a-b)**2)**k for k in ticks]))
    print("  on a route, all joins closed as 'same'   ", row(plus))

if __name__ == '__main__': part1(); part2(); part3()
