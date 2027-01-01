"""Octonions beside dual numbers (e e = 0) and their relatives.   python dual.py"""
import itertools, time
import numpy as np
from octo import table, consistent, null

def small(n, products):
    """A system 1, x, y, .. from the products of its units that are not zero."""
    t = np.zeros((n, n, n))
    for i in range(n): t[0, i, i] = t[i, 0, i] = 1
    for (i, j), v in products.items(): t[i, j] = v
    return t

unit = np.eye(4)
SYSTEMS = {"one e": small(2, {}), "x, y that give nothing together": small(3, {}),
           "round: x x = y y = w": small(4, {(1, 1): unit[3], (2, 2): unit[3]}),
           "x, y, x y, commuting": small(4, {(1, 2): unit[3], (2, 1): unit[3]}),
           "x, y, x y, order matters": small(4, {(1, 2): unit[3], (2, 1): -unit[3]})}
m = np.array([[[1, 0], [0, 1]], [[0, 1], [0, 0]], [[0, 0], [1, 0]], [[1, 0], [0, -1]]], float)      # 1, a, b, a b - b a
SYSTEMS["a whole pair: a b + b a = 1"] = np.einsum("iab,jbc->ijac", m, m).reshape(4, 4, 4) @ np.linalg.inv(m.reshape(4, 4))

def mirrors(t):
    """Sign choices for the units that turn every product round: (x y)* = y* x*."""
    n = len(t)
    for s in itertools.product((1., -1.), repeat=n - 1):
        c = np.array((1.,) + s)
        if np.allclose(t * c, np.einsum("jik,i,j->ijk", t, c, c)): yield c

def first():
    to, co = table(8); rng = np.random.default_rng(1)
    print("1. Is p x p = p consistent for n that share a whole?  (+ the mirror leaves the unit alone, - flips it)")
    for nm, ta in SYSTEMS.items():
        k = len(ta); t = np.einsum("ijk,lmn->iljmkn", to, ta).reshape(8 * k, 8 * k, 8 * k)
        for c in mirrors(ta):
            r = ["yes" if consistent(n, t, np.kron(co, c), rng) else "no " for n in (1, 2, 3, 4)]
            print(f"   {nm:33} mirror {''.join('+' if x > 0 else '-' for x in c):5} n = 1, 2, 3, 4: {'  '.join(r)}")

def grid_basis():
    t, c = table(8); B = []
    for i in range(3): b = np.zeros((3, 3, 8)); b[i, i, 0] = 1; B.append(b)
    for i, j in ((0, 1), (1, 2), (2, 0)):
        for a in range(8): b = np.zeros((3, 3, 8)); b[i, j, a] = 1; b[j, i, a] = c[a]; B.append(b)
    B = np.array(B); G = np.einsum("nika,mkjb,abc->nmijc", B, B, t, optimize=True); G = (G + G.transpose(1, 0, 2, 3, 4)) / 2
    return np.einsum("nmijc,lijc->nml", G, B) / np.einsum("nijk,nijk->n", B, B)

def strong():
    """The turns of the octonions that leave one unit alone: d(x y) = d(x) y + x d(y), d(unit) = 0."""
    t, _ = table(8); E = np.eye(64).reshape(64, 8, 8)                                       # d[r, c]: part r of d(unit c)
    R = [(np.einsum("ijk,rk->ijr", t, d) - np.einsum("ki,kjr->ijr", d, t) - np.einsum("kj,ikr->ijr", d, t)).ravel() for d in E]
    C = np.array([np.concatenate([r, d[:, 1]]) for r, d in zip(R, E)])
    return np.einsum("ij,jkl->ikl", null(C @ C.T).T, E)

def second():
    T, S, rng = grid_basis(), strong(), np.random.default_rng(2)
    C = np.array([np.concatenate([(e @ s - s @ e).ravel() for s in S]) for e in np.eye(64).reshape(64, 8, 8)])
    inner = np.einsum("ij,jkl->ikl", null(C @ C.T).T, np.eye(64).reshape(64, 8, 8))          # what the strong force cannot tell apart
    print(f"\n2. Charges: the same in all three copies, and not seen by the {len(S)} strong turns")
    for nm in list(SYSTEMS)[:4]:
        ta = SYSTEMS[nm]; k = len(ta); n = 27 * k; units = np.eye(k * k).reshape(k * k, k, k); cand = []
        for u in units:
            for s in range(3): d = np.zeros((27, 27)); d[:3, :3] = np.roll(np.eye(3), s, 0); cand.append(np.kron(d, u))
            for q in inner: d = np.zeros((27, 27)); d[3:, 3:] = np.kron(np.eye(3), q); cand.append(np.kron(d, u))
        cand = np.array(cand)
        full = np.einsum("ijk,abc->iajbkc", T, ta).reshape(n, n, n)
        by = lambda y: np.tensordot(full, y, (1, 0))                                         # x -> x times y, as a matrix
        rows = []
        for _ in range(40):
            x, y = rng.normal(size=n), rng.normal(size=n); My, Mx = by(y), by(x)
            rows.append(cand @ (x @ My) - (cand @ x) @ My - (cand @ y) @ Mx)                # the systems here commute
        R = np.concatenate(rows, 1); sol = np.einsum("ij,jkl->ikl", null(R @ R.T).T, cand)
        blind, onto, turning = 0, [], False
        for d in sol:
            b = d[3 * k:11 * k, 3 * k:11 * k].reshape(8, k, 8, k); u = b[0, :, 0, :]; onto.append(u)
            blind = max(blind, abs(b - np.einsum("ij,ab->iajb", np.eye(8), u)).max(), abs(d[:3 * k, :3 * k] - np.kron(np.eye(3), u)).max())
        print(f"   {nm:33} {len(sol)} found; largest difference between a quark place and an electron place: {blind:.0e}")
        if len(sol):
            U = np.array(onto)
            if k >= 3:
                r = np.zeros((k, k)); r[2, 1], r[1, 2] = 1, -1                              # the turn of x into y
                w = np.linalg.lstsq(U.reshape(len(U), -1).T, r.ravel(), rcond=None); turning = np.allclose(w[0] @ U.reshape(len(U), -1), r.ravel())
            print(f"   {'':33} turning x into y is one of them: {'yes' if turning else 'no'}" + ("" if k >= 3 else " (there is only e: it can be stretched, not turned)"))

def third():
    T, rng = grid_basis(), np.random.default_rng(3); print("\n3. What the e part of p x p = p can be, for p in the grid of three")
    L = lambda x: np.einsum("i,ijk->kj", x, T)
    for i in range(3):
        x = rng.normal(size=27); M = L(x)                         # p from x: a polynomial of x that keeps one of its three sizes
        one = np.zeros(27); one[:3] = 1; x2 = M @ x; x3 = M @ x2
        a = np.linalg.lstsq(np.stack([one, x, x2], 1), x3, rcond=None)[0]; s = np.roots([1, -a[2], -a[1], -a[0]]).real
        p = (x2 - (s[1] + s[2]) * x + s[1] * s[2] * one) / ((s[0] - s[1]) * (s[0] - s[2]))
        print(f"   p x p - p: {abs(L(p) @ p - p).max():.0e}   e parts allowed: {27 - np.linalg.matrix_rank(2 * L(p) - np.eye(27), tol=1e-8)}")
    print("   e parts alone: (e x)(e x) = 0, so p x p = p leaves only 0")

if __name__ == "__main__":
    t0 = time.time(); first(); second(); third(); print(f"\n{time.time() - t0:.0f} s")
