"""Which turns are left when a distinction is kept?   python keep.py"""
import itertools, collections
import numpy as np
from family import a, b, N, DIM, bits

dirs = [m for k in range(N) for m in (a[k] + b[k], 1j * (a[k] - b[k]))]              # ten directions, each squares to 1
pairs = list(itertools.combinations(range(10), 2))
turns = [dirs[i] @ dirs[j] for i, j in pairs]                                        # each squares to -1
nothing = np.zeros(DIM, complex); nothing[0] = 1

def null(rows):
    """Real combinations of the 45 turns that give zero."""
    if not len(rows): return np.eye(45)
    _, s, v = np.linalg.svd(np.array(rows)); return v[(s > 1e-9).sum():]

def keep(fixed=(), still=()):
    """Turns that commute with every matrix in fixed, and leave every state in still alone."""
    cols = []
    for t in turns:
        c = [(t @ f - f @ t).ravel() for f in fixed] + [t @ s for s in still]
        c = np.concatenate(c) if c else np.zeros(1); cols.append(np.concatenate([c.real, c.imag]))
    m = np.array(cols).T; m = m[np.abs(m).max(1) > 1e-12] if np.abs(m).max() > 1e-12 else []
    return null(m)

def matrices(v): return [sum(c * t for c, t in zip(r, turns) if abs(c) > 1e-9) for r in v]

def families(ms):
    """States that can be turned into each other."""
    link = sum(np.abs(m) for m in ms) > 1e-9; seen, out = set(), []
    for s in range(DIM):
        if s in seen: continue
        grp, todo = {s}, [s]
        while todo:
            for t in np.nonzero(link[:, todo.pop()])[0]:
                if t not in grp: grp.add(int(t)); todo.append(int(t))
        seen |= grp; out.append(sorted(grp))
    return out

def parts(v):
    """Sizes of the separate groups of turns, by how they combine: (own turns, and those that commute with all)."""
    ms = matrices(v); n = len(ms)
    basis = np.array([m.ravel() for m in ms]); rows = []
    for m in ms: rows.append(np.array([(m @ k - k @ m).ravel() for k in ms]))
    coef = np.linalg.pinv(basis.T); ad = np.array([(coef @ r.T).real for r in rows])
    centre = n - np.linalg.matrix_rank(np.concatenate(list(ad)), tol=1e-7)
    rng = np.random.default_rng(1)
    # matrices that commute with all of ad split it: count the distinct ideals
    A = np.concatenate([np.kron(m, np.eye(n)) - np.kron(np.eye(n), m.T) for m in ad]) if n <= 24 else None
    if A is None: return centre, None
    _, s, vt = np.linalg.svd(A.T @ A); com = vt[(s > 1e-9).sum():].reshape(-1, n, n)
    C = np.tensordot(rng.normal(size=len(com)), com, 1); w = np.linalg.eigvals((C + C.T) / 2).real
    sizes = collections.Counter(np.round(w, 6)); return centre, sorted(sizes.values(), reverse=True)

NAME = {(0, 0): "neutrino", (0, 1): "electron", (2, 0): "up", (2, 1): "down", (3, 1): "antineutrino", (3, 0): "antielectron", (1, 1): "antiup", (1, 0): "antidown"}
def name(s): f = bits(s); return NAME[sum(f[:3]), f[3]]

def main():
    M = np.diag([(-1.) ** sum(bits(s)[:3]) for s in range(DIM)]); mass = a[4] + b[4]
    cases = [("nothing asked", (), ()), ("matter stays matter (M kept)", (M,), ()), ("nothing-filled stays as it is", (), (nothing,)),
             ("both", (M,), (nothing,)), ("both, and the mass pair kept", (M, mass), (nothing,))]
    for text, fx, st in cases:
        v = keep(fx, st); ms = matrices(v); fam = families(ms)
        kinds = collections.Counter(" + ".join(sorted({name(s) for s in g})) + f" ({len(g)})" for g in fam)
        print(f"{text}: {len(v)} turns" + (f", in separate groups of {parts(v)[1]}" if len(v) <= 24 else ""))
        if len(kinds) > 3:
            for k in sorted(kinds): print("     ", k)
        else: print("     ", "; ".join(k if len(k) < 130 else k[:125] + "..." for k in kinds))
    print("\nEvery product of the ten directions, in place of M, with nothing-filled left as it is:")
    found = collections.defaultdict(collections.Counter)
    for mask in range(1, 2 ** 9):                                                    # a product and that of all the others keep the same turns
        S = [i for i in range(10) if mask >> i & 1]
        kept = [p for p, (i, j) in enumerate(pairs) if (i in S) == (j in S)]
        rows = [np.eye(45)[p] for p in range(45) if p not in kept] + list(STILL)
        n = 45 - np.linalg.matrix_rank(np.array(rows), tol=1e-9)
        whole = sum((2 * k in S) and (2 * k + 1 in S) for k in range(5)); split = len(S) - 2 * whole
        if whole + split and split == 0: whole = min(whole, 5 - whole)
        found[n][(f"{whole} and {5 - whole} whole pairs" if split == 0 else "pairs broken up")] += 1
    for n in sorted(found, reverse=True): print(f"   {n:2} turns left:", ", ".join(f"{k} ({c} ways)" for k, c in found[n].items()))
    print("\nWhich half do the weak turns move?  (side G = all pairs filled, even or odd)")
    for m in (0, 1):
        g = {sum(bits(s)) % 2 for s in range(DIM) if sum(bits(s)[:3]) % 2 == m and bits(s)[3] != bits(s)[4]}
        print("   ", ("matter    " if m == 0 else "antimatter"), "only the", " and ".join({0: "even", 1: "odd"}[x] for x in g), "side")

c = np.array([t @ nothing for t in turns]).T; STILL = np.concatenate([c.real, c.imag]); STILL = STILL[np.abs(STILL).max(1) > 0]
if __name__ == "__main__": main()
