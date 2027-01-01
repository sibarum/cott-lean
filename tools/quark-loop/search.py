"""Every small graph of + and x, and the turns it holds.

  python search.py bare     all connected graphs of up to four nodes, nothing typed in
  python search.py halves   the two halves of a quark, with up to three nodes added

Solutions are found by Newton's method from random starts: 24 for every graph (400 where there are fewer than 3000 graphs), and 400 more for each one where a turn
turned up. With 24 alone, a graph that also has a plain solution can pass for one that forces the turn. "Forced" means:
every solution found has it.
"""
import os, sys, itertools, collections, time
for k in ("OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS", "OMP_NUM_THREADS"):
    os.environ[k] = "1"
import numpy as np
np.seterr(all="ignore")
from multiprocessing import Pool

WORKERS = 12
SEED = int(os.environ.get("SEED", "1"))


def patterns(slots, biggest):
    """Ways to share names among slots, each new name used at least twice."""
    out, row = [], [0] * slots
    def go(i, used, counts):
        need = sum(1 for c in counts if c == 1)
        if need > slots - i:
            return
        if i == slots:
            out.append(tuple(row)); return
        for v in range(min(used + 1, biggest)):
            row[i] = v
            if v == used:
                go(i + 1, used + 1, counts + [1])
            else:
                c = counts[:]; c[v] += 1
                go(i + 1, used, c)
    go(0, 0, [])
    return out


def residual(types, g, x):
    a, b, c = (np.take_along_axis(x, g[:, :, k], 1) for k in range(3))
    return np.where(types, a * b, a + b) - c


def newton(types, g, free, x, steps=45):
    """types, g: (N, nodes[, 3]); x: (N, names) start; only names where free is set are changed."""
    N, n = types.shape; V = x.shape[1]
    row = np.arange(N)[:, None]; node = np.arange(n)[None, :]
    for _ in range(steps):
        a, b = np.take_along_axis(x, g[:, :, 0], 1), np.take_along_axis(x, g[:, :, 1], 1)
        J = np.zeros((N, n, V), complex)
        np.add.at(J, (row, node, g[:, :, 0]), np.where(types, b, 1))
        np.add.at(J, (row, node, g[:, :, 1]), np.where(types, a, 1))
        np.add.at(J, (row, node, g[:, :, 2]), -1)
        J = J[:, :, free]
        r = residual(types, g, x)
        H = J @ J.conj().transpose(0, 2, 1)
        H = H + (1e-13 * np.trace(H, axis1=1, axis2=2).real + 1e-30)[:, None, None] * np.eye(n)
        lost = ~(np.isfinite(H).all((1, 2)) & np.isfinite(r).all(1))
        H[lost], r[lost], J[lost] = np.eye(n), 0, 0
        try: y = np.linalg.solve(H, r[:, :, None])
        except np.linalg.LinAlgError: y = np.linalg.pinv(H) @ r[:, :, None]
        d = J.conj().transpose(0, 2, 1) @ y
        d = d[:, :, 0]
        size = np.abs(d).max(1, keepdims=True)
        d = d * np.minimum(1, 1.5 / np.maximum(size, 1e-30))
        d[~np.isfinite(d)] = 0
        x[:, free] -= d
    r = np.abs(residual(types, g, x)).max(1)
    m = np.abs(x)
    return (r < 1e-10) & (m.min(1) > 2e-2) & (m.max(1) < 1e3)


def order(r):
    """Which turn: q if r is a root of one of order q with 3 <= q <= 30, else 0."""
    ok = np.abs(np.abs(r) - 1) < 1e-6
    ang = np.angle(r) / (2 * np.pi)
    out = np.zeros(r.shape, int)
    for q in range(30, 2, -1):
        out = np.where(ok & (np.abs(ang * q - np.round(ang * q)) < 1e-6 * q), q, out)
    half = ok & ((np.abs(ang) < 1e-6) | (np.abs(np.abs(ang) - .5) < 1e-6))
    return np.where(half, 0, out)


def tied(types, g, V):
    """Pairs of names that can only be rescaled together."""
    rows = []
    for t, (a, b, c) in zip(types, g):
        e = np.zeros((2, V))
        if t: e[0, a] += 1; e[0, b] += 1; e[0, c] -= 1
        else: e[0, a] += 1; e[0, c] -= 1; e[1, b] += 1; e[1, c] -= 1
        rows += list(e)
    _, s, vt = np.linalg.svd(np.array(rows))
    null = vt[(s > 1e-9).sum():]
    return [(i, j) for i in range(V) for j in range(i) if not len(null) or np.abs(null[:, i] - null[:, j]).max() < 1e-9]


def canon(types, g, core):
    """One form for graphs that differ only in the order of nodes and of the two inputs."""
    n = len(types); best = None
    for p in itertools.permutations(range(n)):
        if any(types[p[i]] > types[p[i + 1]] for i in range(n - 1)): continue
        names, rows = {}, []
        for i in p:
            a, b, c = g[i]
            def key(v): return v if v < core else names.get(v, 99)
            if key(a) > key(b): a, b = b, a
            r = []
            for v in (a, b):
                if v >= core and v not in names: names[v] = core + len(names)
                r.append(v if v < core else names[v])
            r.sort()
            if c >= core and c not in names: names[c] = core + len(names)
            rows.append((r[0], r[1], c if c < core else names[c]))
        t = tuple(rows)
        if best is None or t < best: best = t
    return tuple(sorted(types)), best


def connected(g, core):
    groups = [set(r) for r in g]
    if core: groups = [{-1 if v < core else v for v in s} for s in groups]
    seen, todo = set(groups[0]) | ({-1} if core else set()), True
    while todo:
        todo = False
        for s in groups:
            if s & seen and not s <= seen: seen |= s; todo = True
    return all(s <= seen for s in groups)


def no_zero(types, g):
    return not any((t == 0 and c in (a, b)) for t, (a, b, c) in zip(types, g))


def make(job):
    n, pats, core = job
    out = set()
    for p in pats:
        g = [p[3 * i:3 * i + 3] for i in range(n)]
        if any(a > b for a, b, _ in g) or not connected(g, core): continue
        for types in itertools.product((0, 1), repeat=n):
            if sum(types) in (0,) and not core: continue
            if no_zero(types, g): out.add(canon(types, g, core))
    return out


CORE = "A B m u v w z S".split()     # A u = w, m v = w, B v = z, m u = z, A + B = S


def core_values(rng, N):
    t, lam, mu = rng.uniform(1.2, 2.5, N), rng.uniform(.6, 1.8, N), rng.uniform(.6, 1.8, N)
    return np.stack([mu * t, mu / t, mu, lam, lam * t, mu * lam * t, mu * lam, mu * (t + 1 / t)], 1)


def solve(job):
    graphs, V, core, starts, seed = job
    rng = np.random.default_rng(seed)
    types = np.array([t for t, _ in graphs], bool); g = np.array([r for _, r in graphs])
    N = len(graphs); seen = [collections.defaultdict(list) for _ in range(N)]; good = np.zeros(N, int)
    for _ in range(starts):
        x = rng.normal(size=(N, V)) + 1j * rng.normal(size=(N, V))
        free = np.arange(core, V)
        if core: x[:, :core] = core_values(rng, N)
        ok = newton(types, g, free, x); good += ok
        for i in range(core, V):
            for j in range(i):
                q = order(np.nan_to_num(x[:, i] / x[:, j]))
                for k in np.nonzero(ok & (q > 0))[0]: seen[k][(i, j)].append(int(q[k]))
    res = []
    for k in range(N):
        if not seen[k]: continue
        allowed = None if core else set(tied(*graphs[k], V))
        forced, possible = set(), set()
        for pair, qs in seen[k].items():
            if allowed is not None and pair not in allowed: continue
            if len(qs) == good[k] and good[k] >= 4 and len(set(qs)) == 1: forced.add((pair, qs[0]))
            else: possible |= {(pair, q) for q, c in collections.Counter(qs).items() if c > 1}
        if forced or possible: res.append((graphs[k], int(good[k]), sorted(forced), sorted(possible)))
    return res, int((good > 0).sum())


def show(graph, names):
    f = lambda v: names[v] if v < len(names) else "nopqr"[v - len(names)]
    return ",  ".join(f"{f(a)} {'x' if t else '+'} {f(b)} = {f(c)}" for t, (a, b, c) in zip(*graph))


def split(xs, k): return [xs[i::k] for i in range(k) if xs[i::k]]


def run(pool, label, graphs, core, starts):
    names = CORE if core else list("abcdef")
    def sweep(graphs, starts, size, s):
        by = collections.defaultdict(list)
        for gr in sorted(graphs): by[1 + max(max(max(r) for r in gr[1]), core - 1)].append(gr)
        jobs = []
        for V, gs in by.items():
            for part in split(gs, len(gs) // size + 1): s += 1; jobs.append((part, V, core, starts, s))
        found, solvable = [], 0
        for r, c in pool.imap_unordered(solve, jobs): found += r; solvable += c
        return found, solvable
    first, solvable = sweep(graphs, starts, 1500, SEED * 100000)
    found, _ = sweep([f[0] for f in first], 400, 100, SEED * 100000 + 50000)
    forced = collections.Counter(q for f in found for q in {q for _, q in f[2]})
    sets = collections.Counter(tuple(sorted({q for _, q in f[2]})) for f in found if f[2])
    poss = collections.Counter(q for f in found for q in {q for _, q in f[3]})
    print(f"\n{label}: {len(graphs)} graphs, {solvable} with a solution that has no 0")
    print("  graphs that force a turn of 1/q, by q:   ", dict(sorted(forced.items())) or "none")
    print("  sets of turns forced together:           ", dict(sets.most_common(8)) or "none")
    print("  graphs where a turn 1/q is only possible:", dict(sorted(poss.items())) or "none")
    first = collections.defaultdict(list)
    for gr, good, fo, po in sorted(found):
        for q in {q for _, q in fo}: first[q].append((gr, [p for p, r in fo if r == q], good))
    for q in sorted(first):
        for gr, pairs, good in first[q][:20 if len(first[q]) <= 20 else 4]:
            nm = lambda v: names[v] if v < len(names) else "nopqr"[v - len(names)]
            print(f"    1/{q}: {show(gr, names)}    turn: {', '.join(nm(i) + '/' + nm(j) for i, j in pairs)}   ({good} solutions)")
    sys.stdout.flush()


def main():
    t0 = time.time(); mode = sys.argv[1]; top = int(sys.argv[2]) if len(sys.argv) > 2 else (4 if mode == "bare" else 3)
    with Pool(WORKERS) as pool:
        for n in range(1, top + 1):
            if mode == "bare":
                pats, core = patterns(3 * n, 3 * n // 2), 0
            else:
                core, pats = len(CORE), set()
                for j in range(1, 3 * n - 1):                     # j slots on names that are already there
                    for names in patterns(3 * n - j, n + 1):
                        if max(names) + 1 < n: continue           # fewer new names than nodes: nothing new is solved for
                        for where in itertools.combinations(range(3 * n), j):
                            base = list(names); rest = [i for i in range(3 * n) if i not in where]
                            row = [-1] * (3 * n)
                            for i, v in zip(rest, names): row[i] = core + v
                            pats.add((tuple(row)))
                full = []
                for row in pats:
                    gaps = [i for i, v in enumerate(row) if v < 0]
                    for vs in itertools.product(range(core), repeat=len(gaps)):
                        r = list(row)
                        for i, v in zip(gaps, vs): r[i] = v
                        if all(r[3 * k] <= r[3 * k + 1] for k in range(n)): full.append(tuple(r))
                pats = full
            graphs = set()
            for part in pool.imap_unordered(make, [(n, p, core) for p in split(pats, 48)]): graphs |= part
            run(pool, f"{n} node{'s' if n > 1 else ''}" + (" added" if core else ""), graphs, core, 400 if len(graphs) < 3000 else 24)
    print(f"\n{time.time() - t0:.0f} s, seed {SEED}")


if __name__ == "__main__":
    main()
