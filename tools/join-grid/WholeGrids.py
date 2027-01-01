"""Are ends rare when whole grids are counted, and not one link at a time?

Every node is a x with three ports, x y z = 1 in its own names, and every link is one of the four ways: same, crossed (x to 1/x), mirror (x to -x), opposite.
An end is a hexagon with an odd number of crossed links round it. Two ways to count a grid:

  fits    how many values hold in all the ports at once. With x = +-e^l the nodes say that three l add to 0, and a crossed link is a minus sign.
  squares the number for the grid is a sum over one two-valued index per node, as in JoinGrid.py, and its square is the weight.

Part 1: small graphs, every pattern, both counts.      Part 2: fits, exactly on 9 hexagons, and by sampling on larger grids.
Part 3: squares, with the shares of links from AllLinks.py, eighths included.
Run:  python tools/join-grid/WholeGrids.py       (about a minute)
"""
import numpy as np, itertools, math
from numba import njit
from JoinGrid import SMALL, odds, is_cut, digits, CROSSED, MIRROR, W, honeycomb

def rank2(M):
    M = M.copy() % 2; r = 0
    for c in range(M.shape[1]):
        p = np.flatnonzero(M[r:, c])
        if len(p) == 0: continue
        M[[r, r+p[0]]] = M[[r+p[0], r]]
        for i in np.flatnonzero(M[:, c]):
            if i != r: M[i] ^= M[r]
        r += 1
        if r == len(M): break
    return r

def part1():
    print("PART 1. Small graphs, every pattern of the four ways")
    for name in ('all four joined', 'chain of double links', 'three to three'):
        n, edges = SMALL[name]; E = len(edges); D = digits(E); p = odds(n, edges)
        cs = np.array(list(itertools.product((0,1), repeat=E)))
        cut = np.array([is_cut(n, edges, c) for c in cs]); dim = []
        for c in cs:
            # in JoinGrid's names a link that is "same" joins equal l, so the nodes see +l and +l; x y z = 1 wants the two-valued index read the same at both ends
            A = np.zeros((n, E))
            for e, (a, b) in enumerate(edges): A[a, e] += 1; A[b, e] += 1 if c[e] else -1
            dim.append(E - np.linalg.matrix_rank(A))
        dim = np.array(dim)
        S = np.zeros((n, E), int)
        for e, (a, b) in enumerate(edges): S[a, e] ^= 1; S[b, e] ^= 1
        fits = np.array([rank2(np.c_[S, np.eye(n, dtype=int)[[b for a, b in edges]].T @ m % 2]) == rank2(S) for m in cs])
        even = cs.sum(1) % 2 == 0
        key = lambda B: B @ (1 << np.arange(E)[::-1])
        f = fits[key(MIRROR[D])]; k = cut[key(CROSSED[D])]
        print(f"  {name:22s} values fit in {f.sum():6d} of {4**E:6d}, exactly when the mirrors are even: {np.array_equal(fits, even)}; free numbers: {set(dim[cut].tolist())} if every loop cancels, {set(dim[~cut].tolist())} if not;"
              f" squares: {(p>1e-12).sum()} not zero, exactly when both hold: {np.array_equal(p>1e-12, f & k)}")

# ---------- fits on the hexagon grid
def exact_gauss(L, p):
    """Every pattern of ends on a small grid. Weight of a pattern: the volume of fitting l, each l weighted by a bell curve = det(A A^T)^(-1/2). Patterns where every loop cancels are left out: theirs is infinite."""
    n, E, F = honeycomb(L); Z = {}
    import collections
    # one representative for each pattern of loops: crossed links off a spanning tree are free
    seen, tree, todo = {0}, set(), [0]
    while todo:
        a = todo.pop()
        for e, (u, v) in enumerate(E):
            for x, y in ((u, v), (v, u)):
                if x == a and y not in seen: seen.add(y); tree.add(e); todo.append(y)
    free = [e for e in range(len(E)) if e not in tree]
    sides = np.array(list(itertools.product((0,1), repeat=n-1)), dtype=np.int8); sides = np.c_[np.zeros(len(sides), np.int8), sides]
    base = (sides[:, E[:,0]] ^ sides[:, E[:,1]]) if p != .5 else None
    tot, acc, flat = 0., 0., [0., 0]
    hist = np.zeros(len(F)+1)
    for bits in itertools.product((0,1), repeat=len(free)):
        c = np.zeros(len(E), np.int8); c[free] = bits
        if not any(bits): continue
        A = np.zeros((n, len(E))); A[E[:,0], range(len(E))] += 1; A[E[:,1], range(len(E))] += np.where(c, 1, -1)
        ends = int((c[F].sum(1) % 2).sum())
        g = 1. if p == .5 else ((p/(1-p))**(base ^ c).sum(1)).sum()
        w = g*np.linalg.det(A @ A.T)**-.5
        hist[ends] += w; flat[0] += g*ends; flat[1] += g
    hist /= hist.sum()
    return (hist @ np.arange(len(F)+1))/len(F), flat[0]/flat[1]/len(F)

@njit(cache=True)
def w(kind, k):
    k = abs(k)
    if kind == 0: return math.exp(-k*k/2)
    if kind == 1: return 1/math.cosh(k)
    if kind == 2: return math.exp(-k)
    return 1. if k < 1e-6 else k/math.sinh(k)

@njit(cache=True)
def run(kind, p, near, edges, faces, sweeps, warm, cap, step, seed, cond):
    """The delta at each node written as an integral over k: weight of a grid = product over links of w(k-k') if plain, w(k+k') if crossed. Given the k, the links are independent."""
    np.random.seed(seed); n = len(near); k = np.random.randn(n)*.3; cr = np.zeros(len(edges), np.int64)
    s, m, size, lines = 0., 0, 0., 0.; s2 = 0.; block = 0.; nb = 0
    for t in range(sweeps+warm):
        for v in range(n):
            q = k[v] + step*(2*np.random.random()-1)
            if abs(q) > cap: continue
            r = 1.
            for j in range(3):
                u = k[near[v, j]]
                r *= ((1-p)*w(kind, q-u)+p*w(kind, q+u))/((1-p)*w(kind, k[v]-u)+p*w(kind, k[v]+u))
            if np.random.random() < r: k[v] = q
        if t < warm: continue
        for e in range(len(edges)):
            a, b = k[edges[e,0]], k[edges[e,1]]; x = p*w(kind, a+b); y = (1-p)*w(kind, a-b)
            cr[e] = np.random.random()*(x+y) < x
        x = 0
        for f in range(len(faces)):
            z = 0
            for j in range(6): z ^= cr[faces[f, j]]
            x += z
        if cond and x == 0:       # no ends at all; a loop round the doughnut may still not cancel, so this leaves out a little more than exact_gauss does
            continue
        s += x/len(faces); m += 1; size += np.abs(k).mean()
        block += x/len(faces)
        if m % 200 == 0: s2 += (block/200)**2; block = 0.; nb += 1
    mean = s/m
    return mean, math.sqrt(max(s2/max(nb,1)-mean**2, 0)/max(nb,1)), size/m, m

def near_of(n, E):
    N = [[] for _ in range(n)]
    for a, b in E: N[a].append(b); N[b].append(a)
    return np.array(N)

def part2():
    print("\nPART 2. Fits on the hexagon grid: share of hexagons with an end")
    for p in (.5, .186):
        ex, flat = exact_gauss(3, p)
        print(f"  9 hexagons, links crossed {p}: exact {ex:.4f} (grids where every loop cancels left out; with every grid counted once {flat:.4f})")
    for p in (.5, .186):
        alone = (1-(1-2*p)**6)/2
        print(f"  links crossed {p}: one link at a time {alone:.3f}")
        for kind, name in enumerate(("bell curve", "equal angles", "Lorentz", "equal angles, both ends")):
            out = []
            for L, sw in ((8, 20000), (16, 8000), (32, 3000)):
                n, E, F = honeycomb(L)
                a, err, size, m = run(kind, p, near_of(n, E), E, F, sw, sw//4, 1e9, 1.5, 5, False); out.append(f"{a:.4f}+-{err:.4f} (k {size:.2f})")
            print(f"    {name:26s} 64, 256, 1024 hexagons: " + "  ".join(out), flush=True)

# ---------- squares
SHARE = np.array([.48860, .10403, .32494, .08158]); EIGHTH = .000858        # AllLinks.py, every direction, 16 units. Order: same, crossed, mirror, opposite
R8 = np.array([[1,-1],[1,1]])/2**.5

def four_nodes(share, t):
    """All 8^6 ways to fill the links between four joined nodes, each weighted by its share and the square of its number. Returns how often a link is an eighth, and is crossed."""
    n, edges = SMALL['all four joined']; M = np.concatenate([W, [x @ R8 for x in W]]); pr = np.r_[share, [t/4]*4]
    S = np.array(list(itertools.product((0,1), repeat=n))); amp = np.ones((1, len(S))); q = np.ones(1)
    for a, b in edges:
        amp = (amp[:, None, :]*M[None][:, :, S[:,a], S[:,b]]).reshape(-1, len(S)); q = (q[:, None]*pr).reshape(-1)
    q = q*amp.sum(1)**2; q /= q.sum(); D = np.array(np.unravel_index(np.arange(8**6), (8,)*6)).T
    return q @ (D > 3).mean(1), q @ ((D == 1) | (D == 3)).mean(1)

def four_nodes_short(share, t):
    """The same from the short form: one side per node, a link between equal sides weighs same + mirror + t/2, between unequal ones crossed + opposite + t/2.
    The second term is where the two factors of the square use opposite sides throughout; it dies out with size."""
    n, edges = SMALL['all four joined']; a, b = share[0]+share[2], share[1]+share[3]; a2, b2 = share[0]-share[2], share[1]-share[3]
    z = e = c = 0.
    for s in itertools.product((0,1), repeat=n):
        d = [s[i] ^ s[j] for i, j in edges]; w1 = np.prod([(b if x else a)+t/2 for x in d]); w2 = np.prod([abs(b2) if x else abs(a2) for x in d])
        z += w1+w2; e += w1*np.mean([t/2/((b if x else a)+t/2) for x in d]); c += w1*np.mean([x*b/(b+t/2) for x in d])+w2*np.mean(d)
    return e/z, c/z

@njit(cache=True)
def ising(a, b, t, near, edges, faces, sweeps, warm, seed):
    np.random.seed(seed); n = len(near); s = np.zeros(n, np.int64); K = math.log((b+t/2)/(a+t/2)); cr = ei = to = 0.; x = np.zeros(len(edges))
    for q in range(sweeps+warm):
        for v in range(n):
            u = 0
            for j in range(3): u += s[near[v,j]] ^ s[v]
            if np.random.random() < math.exp(K*(3-2*u)): s[v] ^= 1
        if q < warm: continue
        for e in range(len(edges)):
            d = s[edges[e,0]] ^ s[edges[e,1]]; x[e] = t/2/((b if d else a)+t/2); cr += d/len(edges)
        ei += x.mean()
        for f in range(len(faces)):
            none = 1.
            for j in range(6): none *= 1-x[faces[f,j]]
            to += (1-none)/len(faces)
    return cr/sweeps, ei/sweeps, to/sweeps

def part3():
    print("\nPART 3. Squares")
    rng = np.random.default_rng(1); n, edges = SMALL['three to three']; ok = True
    D = digits(len(edges)); p = odds(n, edges)
    mul = np.array([[next(k for k in range(4) if np.allclose(abs(W[i] @ W[j]), abs(W[k])) and (MIRROR[k] == MIRROR[i] ^ MIRROR[j])) for j in range(4)] for i in range(4)])
    for _ in range(20):
        link = rng.integers(0, 4, len(edges)); total = mul[D, link]                # a given link, and the way its join closed
        occurs = p[np.ravel_multi_index(total.T, (4,)*len(edges))] > 1e-12
        lc = is_cut(n, edges, CROSSED[link])
        ways = np.unique(CROSSED[D[occurs]], axis=0)
        ok &= all(is_cut(n, edges, c ^ CROSSED[link]) for c in ways) and all(is_cut(n, edges, c) == lc for c in ways)
    print(f"  links given at random, joins free to close in any way: link and way together always cancel round every loop, 20 tries: {ok}")
    for t in (EIGHTH, .1, .5):
        x, y = four_nodes(SHARE, t), four_nodes_short(SHARE, t)
        print(f"  four joined nodes, eighths {t}: eighth, crossed: all written out {x[0]:.6f} {x[1]:.6f}, short form {y[0]:.6f} {y[1]:.6f}")
    for name, sh, t in (("every direction, 16 units", SHARE, EIGHTH), ("whole numbers, 15 units", np.array([.37830,.16825,.29976,.13195]), .021721)):
        for L, sw in ((16, 6000), (32, 2500)):
            n, E, F = honeycomb(L); c, e, h = ising(sh[0]+sh[2], sh[1]+sh[3], t, near_of(n, E), E, F, sw, sw//3, 3)
            print(f"  {name}, {L*L} hexagons: links that are an eighth {e:.3%} (one at a time {t:.3%}), hexagons with an eighth in them {h:.3%} (one at a time {1-(1-t)**6:.3%}), sides differ {c:.3f}")

if __name__ == '__main__':
    import sys; todo = sys.argv[1:] or '123'
    for k in todo: {'1': part1, '2': part2, '3': part3}[k]()
