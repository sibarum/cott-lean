"""Four ways to have a family more than once: does any give three?   python three.py"""
import collections, itertools, math
import numpy as np
from multiprocessing import Pool
import search

# 1. more pairs of the same kind ------------------------------------------------------------------------------------
def more_pairs():
    print("1. More pairs of the same kind, all counted in the side (even or odd)")
    for k in range(5):
        c = collections.Counter()
        for s in itertools.product((0, 1), repeat=5 + k):
            if sum(s) % 2: continue                                     # one side, as a single kind of light would see it
            matter = (s[0] + s[1] + s[2]) % 2 == 0; weak = s[3] != s[4]
            c["as in nature" if matter != weak else "mirrored"] += 1    # even side: weak turns move antimatter only
        print(f"   {k} more: {c['as in nature'] // 16} as in nature, {c['mirrored'] // 16} mirrored")

# 2. solutions of small graphs --------------------------------------------------------------------------------------
def count(job):
    graphs, V, seed = job; rng = np.random.default_rng(seed); N = len(graphs)
    types = np.array([t for t, _ in graphs], bool); g = np.array([r for _, r in graphs]); got = [[] for _ in graphs]
    for i in range(160):
        x = (rng.normal(size=(N, V)) + 1j * rng.normal(size=(N, V))) * (.3 if i % 4 == 0 else 1.2)
        search.newton(types, g, np.arange(V), x, 70)
        ok = np.abs(search.residual(types, g, x)).max(1) < 1e-9
        for k in np.nonzero(ok)[0]:
            if len(got[k]) <= 16 and not any(np.abs(x[k] - y).max() < 1e-3 for y in got[k]): got[k].append(x[k].copy())
    return [len(s) for s in got]

def small_graphs(pool):
    print("\n2. Small graphs of + and x with a few solutions: how many solutions do they have, all zeros included?")
    for n in (1, 2, 3):
        gs = set()
        for part in pool.imap_unordered(search.make, [(n, p, 0) for p in search.split(search.patterns(3 * n, 3 * n // 2), 24)]): gs |= part
        by = collections.defaultdict(list)
        for g in sorted(gs): by[1 + max(max(r) for r in g[1])].append(g)
        jobs = [(p, V, 7 * i + V) for V, l in by.items() for i, p in enumerate(search.split(l, 8))]
        c = collections.Counter(x for r in pool.map(count, jobs, chunksize=1) for x in r); many = sum(v for k, v in c.items() if k > 16)
        print(f"   {n} node{'s' * (n > 1)}:", ", ".join(f"{k}: {v}" for k, v in sorted(c.items()) if k <= 16), f";  without end: {many}")

# 3. how many p share a whole ---------------------------------------------------------------------------------------
def conj(x): y = -x; y[..., 0] = x[..., 0]; return y
def mul(x, y):
    """Products of numbers with 1, 2, 4, 8 or 16 parts, each system made of pairs from the one before."""
    n = x.shape[-1]
    if n == 1: return x * y
    a, b, c, d = x[..., :n // 2], x[..., n // 2:], y[..., :n // 2], y[..., n // 2:]
    return np.concatenate([mul(a, c) - mul(conj(d), b), mul(d, a) + mul(b, conj(c))], -1)
def grid(x, y): return sum(mul(x[:, k][:, None], y[k][None]) for k in range(len(x)))
def half(x, y): return (grid(x, y) + grid(y, x)) / 2
def consistent(size, parts, rng):
    """Is p x p = p well behaved there?  The test is (x y)(x x) = x (y (x x)), with the order averaged out."""
    def draw():
        m = rng.normal(size=(size, size, parts)); return (m + conj(m.transpose(1, 0, 2).copy())) / 2
    worst = 0
    for _ in range(20):
        x, y = draw(), draw(); xx = half(x, x); worst = max(worst, np.abs(half(half(x, y), xx) - half(x, half(y, xx))).max())
    return worst < 1e-9

def wholes():
    print("\n3. Grids with n places on the diagonal, so n different p that add to 1. Does p x p = p stay consistent?")
    rng = np.random.default_rng(3); names = {1: "ordinary numbers", 2: "complex", 4: "quaternions", 8: "octonions", 16: "sixteen parts"}
    for parts, nm in names.items(): print(f"   {nm:17}", "  ".join(f"n = {n}: {'yes' if consistent(n, parts, rng) else 'no '}" for n in range(1, 7)))
    print("   room in the largest grid of octonions, n = 3:", 3 + 3 * 8, "numbers. Three families with both halves and their opposites have", 3 * 32, "states,")
    print("   and", 3 * 16, "if each state and its opposite share one.")

# 4. masses ---------------------------------------------------------------------------------------------------------
def ratio(m): return sum(m) / sum(math.sqrt(x) for x in m) ** 2
def masses():
    print("\n4. Masses, in MeV (Particle Data Group). Alignment of the roots with (1, 1, 1) is 1 / (3 x ratio)")
    sets = {"electron, muon, tau": (0.51099895, 105.6583755, 1776.93), "up, charm, top": (2.16, 1273., 172570.), "down, strange, bottom": (4.70, 93.5, 4183.)}
    for nm, m in sets.items(): print(f"   {nm:22} ratio {ratio(m):.6f}   alignment {1 / 3 / ratio(m):.6f}")
    e, mu, tau = sets["electron, muon, tau"]
    print(f"   with tau 0.09 heavier or lighter: {ratio((e, mu, tau + .09)):.6f}, {ratio((e, mu, tau - .09)):.6f}")
    lo, hi = 1000., 3000.
    for _ in range(80):
        mid = (lo + hi) / 2; lo, hi = (mid, hi) if ratio((e, mu, mid)) < 2 / 3 else (lo, mid)
    print(f"   alignment exactly 1/2 would need tau = {lo:.3f}. Measured: 1776.93, give or take 0.09")
    r = np.sqrt([e, mu, tau]); z = (r / r.mean() * np.exp(-2j * np.pi * np.arange(3) / 3)).mean()
    print(f"   the same as three places a third of a turn apart on a circle: root = M (1 + 2 |z| cos(d + k/3 turn)), |z|^2 = {abs(z) ** 2:.6f}")
    rng = np.random.default_rng(4); t = np.exp(rng.uniform(0, math.log(4000), (4_000_000, 3))); q = t.sum(1) / np.sqrt(t).sum(1) ** 2
    print(f"   three masses drawn at random over the same range come this close to 2/3 once in {1 / max((np.abs(q - 2 / 3) < abs(ratio((e, mu, tau)) - 2 / 3)).mean(), 1e-9):,.0f} draws")

if __name__ == "__main__":
    more_pairs()
    with Pool(12) as pool: small_graphs(pool)
    wholes(); masses()
