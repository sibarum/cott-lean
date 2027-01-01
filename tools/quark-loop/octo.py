"""Do the weak pairs fit beside the octonions, with three as the limit?   python octo.py"""
import itertools, time
import numpy as np

def table(n):
    """Products of the units of a system with n parts, and what its mirror does to each unit."""
    from three import mul, conj
    e = np.eye(n); return np.array([[mul(x[None], y[None])[0] for y in e] for x in e]), np.array([1.] + [-1.] * (n - 1))

def system(A, B, mirror_b=True):
    (ta, ca), (tb, cb) = table(A), table(B)
    t = np.einsum("ijk,lmn->iljmkn", ta, tb).reshape(A * B, A * B, A * B)
    return t, np.kron(ca, cb if mirror_b else np.ones(B))

def consistent(n, t, c, rng):
    grid = lambda x, y: np.einsum("ika,kjb,abc->ijc", x, y, t, optimize=True)
    half = lambda x, y: (grid(x, y) + grid(y, x)) / 2
    def draw(): m = rng.normal(size=(n, n, len(c))); return (m + m.transpose(1, 0, 2) * c) / 2
    worst = 0
    for _ in range(4):
        x, y = draw(), draw(); xx = half(x, x); worst = max(worst, abs(half(half(x, y), xx) - half(x, half(y, xx))).max())
    return worst < 1e-8

def first():
    print("1. Octonions times a second system, both mirrored. Is p x p = p consistent for n that share a whole?")
    rng = np.random.default_rng(1)
    for nm, A, B, mb in (("octonions alone", 8, 1, True), ("times complex", 8, 2, True), ("times quaternions", 8, 4, True),
                         ("quaternions times quaternions", 4, 4, True), ("octonions, second system as plain complex numbers", 8, 2, False)):
        t, c = system(A, B, mb)
        print(f"   {nm:50} {A * B:2} places:  " + "  ".join(f"n = {n}: {'yes' if consistent(n, t, c, rng) else 'no '}" for n in (1, 2, 3, 4)))

def null(m, tol=1e-8):
    w, v = np.linalg.eigh(m); return v[:, w < tol * max(1, w[-1])]

def second():
    t, c = table(8); off = [(0, 1), (1, 2), (2, 0)]
    basis = []
    for i in range(3): m = np.zeros((3, 3, 8)); m[i, i, 0] = 1; basis.append(m)
    for i, j in off:
        for a in range(8): m = np.zeros((3, 3, 8)); m[i, j, a] = 1; m[j, i, a] = c[a]; basis.append(m)
    B = np.array(basis); norm = np.einsum("nijk,nijk->n", B, B)
    G = np.einsum("nika,mkjb,abc->nmijc", B, B, t, optimize=True); G = (G + G.transpose(1, 0, 2, 3, 4)) / 2
    T = np.einsum("nmijc,lijc->nml", G, B) / norm                                       # the grid's product, 27 numbers
    n = 27; N = np.zeros((n * n, n * n)); idx = lambda r, c: r * n + c                  # D[r, c]: part r of D applied to c
    for x in range(n):
        for y in range(x, n):
            row = np.zeros((n, n * n))
            for z in range(n):
                if T[x, y, z]:
                    for r in range(n): row[r, idx(r, z)] += T[x, y, z]
                for r in range(n):
                    row[r, idx(z, x)] -= T[z, y, r]; row[r, idx(z, y)] -= T[x, z, r]
            N += row.T @ row
    turns = null(N).T.reshape(-1, n, n)
    print(f"\n2. Turns that keep the rules of the grid of three: {len(turns)}")
    def only(ts, cond):
        """Combinations of ts for which the linear condition gives zero."""
        C = np.array([cond(d).ravel() for d in ts]); return np.einsum("ij,jkl->ikl", null(C @ C.T).T, ts)
    each = only(turns, lambda d: d[:, :3]); print(f"   that leave each of the three copies to itself: {len(each)}")
    P = np.zeros((n, n))
    for i in range(3):
        P[(i + 1) % 3, i] = 1
        for a in range(8): P[3 + 8 * ((i + 1) % 3) + a, 3 + 8 * i + a] = 1
    assert abs(np.einsum("nml,kl->nmk", T, P) - np.einsum("an,bm,abk->nmk", P, P, T)).max() < 1e-12
    alike = only(each, lambda d: P @ d - d @ P); print(f"   and do the same in all three: {len(alike)}")
    strong = only(alike, lambda d: d[:, [4]])                                           # leave one unit alone: 8 = 1 + 1 + 3 + 3
    print(f"   of these, the ones that see an octonion as 1, 1, 3, 3 (the strong force): {len(strong)}")
    com = lambda ts: only(ts, lambda d: np.array([d @ s - s @ d for s in strong]))
    free = com(each); print(f"\n   Could be a charge (commute with the strong turns, each copy to itself): {len(free)}")
    print(f"   the same in all three copies: {len(com(alike))}")
    print("   what they do, as turns of (the 1, 1 part; the 3, 3 part) of copy 1, 2, 3:")
    for d in free:
        r = []
        for k in range(3):
            b = d[3 + 8 * k:11 + 8 * k, 3 + 8 * k:11 + 8 * k]; rest = b[2:, 2:]
            r.append((b[1, 0], np.sqrt(abs(np.trace(rest @ rest)) / 6) * np.sign(rest[1, 0] if abs(rest[1, 0]) > 1e-9 else 1)))
        s = max(abs(v) for q in r for v in q); print("      ", "   ".join(f"({a / s:+.3f}; {b / s:+.3f})" for a, b in r), "   sum over copies:", f"({sum(q[0] for q in r) / s:+.3f}; {sum(q[1] for q in r) / s:+.3f})")
    mult = np.array([T[x].T for x in range(n)])                                         # wider rule: only the joint J of the grid is kept
    wide = np.concatenate([turns, mult[3:], [mult[0] - mult[1], mult[1] - mult[2]]])
    diag = lambda d: np.concatenate([d[:3, 3:].ravel(), d[3:, :3].ravel(), *[d[3 + 8 * i:11 + 8 * i, 3 + 8 * j:11 + 8 * j].ravel() for i in range(3) for j in range(3) if i != j]])
    w = only(only(wide, diag), lambda d: P @ d - d @ P)
    print(f"\n   If only the joint J of the grid has to stay: {len(wide)} turns; each copy to itself and all alike: {len(w)}; of those commuting with the strong ones: {len(com(w))}")

if __name__ == "__main__":
    t0 = time.time(); first(); second(); print(f"\n{time.time() - t0:.0f} s")
