"""What can hold the mass pair (x, y) at a size, with no number typed in?   python hold.py"""
import itertools, collections, sys, time
import numpy as np
from multiprocessing import Pool
import search
from open_mass import steps


def turns_freely(graph, V):
    rows = []
    for t, (a, b, c) in zip(*graph):
        def e(*ps):
            r = [0] * V
            for v, s in ps: r[v] += s
            return r
        rows += [e((a, 1), (b, 1), (c, -1))] if t else [e((a, 1), (c, -1)), e((b, 1), (c, -1))]
    rows.append([1, 1] + [0] * (V - 2))                       # y turns against x
    return steps(rows, [1] + [0] * (V - 1)) == 0


def sizes(job):
    graphs, V, seed = job
    rng = np.random.default_rng(seed); N = len(graphs)
    types = np.array([t for t, _ in graphs], bool); g = np.array([r for _, r in graphs])
    got = [[] for _ in graphs]
    for _ in range(120):
        x = rng.normal(size=(N, V)) * 1.3 + 1j * rng.normal(size=(N, V)) * 1.3
        ok = search.newton(types, g, np.arange(V), x)
        for k in np.nonzero(ok)[0]: got[k].append(x[k, 0] * x[k, 1])
    out = []
    for gr, vals in zip(graphs, got):
        kinds = []
        for v in vals:
            if not any(abs(v - w) < 1e-5 for w in kinds): kinds.append(v)
        if len(vals) >= 12 and len(kinds) <= 8 and len(kinds) <= len(vals) / 3: out.append((gr, kinds))
    return out


KEPT = {}                                                    # the graphs that hold a size, for joined.py


def name(v): return float(f"{v:.5g}")


def find(pool, n):
    pats = []
    for j in range(2, 3 * n + 1):
        new = search.patterns(3 * n - j, n) if 3 * n - j else [()]
        for names in new:
            for where in itertools.combinations(range(3 * n), j):
                for xy in itertools.product((0, 1), repeat=j):
                    if len(set(xy)) < 2: continue
                    row = [0] * (3 * n); it, ix = iter(names), iter(xy)
                    for i in range(3 * n): row[i] = next(ix) if i in where else 2 + next(it)
                    if all(row[3 * k] <= row[3 * k + 1] for k in range(n)): pats.append(tuple(row))
    graphs = set()
    for s in pool.imap_unordered(search.make, [(n, p, 2) for p in search.split(pats, 48)]): graphs |= s
    swap = lambda gr: search.canon(gr[0], tuple(tuple({0: 1, 1: 0}.get(v, v) for v in r) for r in gr[1]), 2)
    graphs = sorted({min(g, swap(g)) for g in graphs})
    size = lambda gr: max(2, 1 + max(max(r) for r in gr[1]))
    free = [g for g in graphs if turns_freely(g, size(g))]
    jobs = [(p, V, 100 * n + 10 * V + i) for V in range(2, 9)
            for i, p in enumerate(search.split([g for g in free if size(g) == V], 12))]
    held = [h for r in pool.imap_unordered(sizes, jobs) for h in r]
    print(f"\n{n} node{'s' * (n > 1)}: {len(graphs)} graphs, {len(free)} let the pair turn freely, {len(held)} also hold its size")
    KEPT[n] = [h[0] for h in held]
    c = collections.Counter()
    for _, ks in held:
        for v in {name(v.real) for v in ks if abs(v.imag) < 1e-6 and v.real > 0}: c[v] += 1
    print("  sizes x y that a mass could have (above 0):", ", ".join(f"{v:g} ({m} graphs)" for v, m in sorted(c.items())) or "none")
    for gr, ks in sorted(held, key=lambda h: h[0])[:8 if n > 2 else 20]:
        print("   ", search.show(gr, ["x", "y", "p", "q", "r"]), "   x y =", ", ".join(f"{v.real:.4g}" + (f"{v.imag:+.4g}i" if abs(v.imag) > 1e-6 else "") for v in ks))
    sys.stdout.flush()


def jiggle():
    """y is the mirror of x, so x y = s >= 0. In the second graph the other direction of p is summed
    by hand, which gives the root. Share of the weight exp(-mismatch/T) that is held, s + p above the middle."""
    print("\nJiggling. The share of the time that the pair is held, as it cools:")
    print("    T        no number typed in:       no number typed in:      one 1 typed in:")
    print("             x y = p, p p = p          x y = p, p x = x         x y = 1, share below a tenth")
    for T in (.03, .01, .003, .001, .0003, .0001):
        h = np.sqrt(T) / 12; r = np.arange(h / 2, 1.75, h)[:, None]; s = r * r; p = np.arange(-1.5, 2.5, h)[None, :]
        w = r * np.exp(-((s - p) ** 2 + (p * p - p) ** 2) / T); a = w[np.broadcast_to(p > .5, w.shape)].sum() / w.sum()
        w = r * np.exp(-((s - p) ** 2 + s * (p - 1) ** 2) / T) / np.sqrt(1 + s); b = w[np.broadcast_to(p > .5, w.shape)].sum() / w.sum()
        w = r * np.exp(-((s - 1) ** 2) / T); d = w[s < .1].sum() / w.sum()
        print(f"  {T:7.4f}        {a:.3f}                     {b:.3f}                    {d:.1e}")


if __name__ == "__main__":
    t = time.time()
    with Pool(12) as pool:
        for n in (1, 2, 3): find(pool, n)
    jiggle(); print(f"\n{time.time() - t:.0f} s")
