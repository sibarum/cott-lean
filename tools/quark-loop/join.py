"""Can joining links into loops rule out the unwanted turns? And if not, what does?   python join.py"""
import itertools
import numpy as np
from family import DIM, bits
from keep import keep, turns, null, matrices, parts, families, name, nothing

B = np.array([t.ravel() for t in turns]); BH = B.conj().T / DIM                      # the 45 are at right angles, length 32
coords = lambda ms: np.real(np.array([m.ravel() for m in ms]) @ BH)

def span(v):
    if not len(v): return np.zeros((0, 45))
    _, s, w = np.linalg.svd(v, full_matrices=False); return w[s > 1e-8]

AD = np.array([coords([x @ y - y @ x for y in turns]) for x in turns])               # [i, j, k]: turn i with turn j gives k
bracket = lambda u, v: np.einsum("ai,bj,ijk->abk", u, v, AD).reshape(-1, 45)

def close(v):
    """Everything that turns in v make when they are joined one after the other."""
    v = span(v)
    while True:
        w = span(np.concatenate([v, bracket(v, v)]))
        if len(w) == len(v): return v
        v = w

def pieces(v):
    """The other turns, in the smallest groups that the turns in v carry into themselves."""
    rest = null(v); act = np.einsum("ai,bj,ijk,ck->abc", v, rest, AD, rest); n = len(rest)
    A = np.concatenate([np.kron(m, np.eye(n)) - np.kron(np.eye(n), m.T) for m in act])
    _, s, w = np.linalg.svd(A.T @ A); com = w[(s > 1e-9).sum():].reshape(-1, n, n)
    C = np.tensordot(np.random.default_rng(2).normal(size=len(com)), com, 1); ev, U = np.linalg.eigh(C + C.T); out = []
    for e in sorted(set(np.round(ev, 6))): out.append(U[:, np.abs(ev - e) < 1e-5].T @ rest)
    return out

def unit(s): v = np.zeros(DIM, complex); v[s] = 1; return v
def own(s): v = unit(s); return np.outer(v, v)                                        # kept: the state turns only as a whole

def main():
    M = np.diag([(-1.) ** sum(bits(s)[:3]) for s in range(DIM)])
    twelve = keep((M,), (nothing,)); nature = span(twelve)
    same = lambda v: len(v) == 12 and len(span(np.concatenate([v, nature]))) == 12
    keepsM = lambda v: all(abs(M @ m - m @ M).max() < 1e-9 for m in matrices(v))

    rest = pieces(twelve); print("Besides nature's 12 there are 33 turns, in groups of", sorted(len(p) for p in rest))
    mix = [p for p in rest if not keepsM(p)]
    g = lambda m, t: np.eye(DIM) * np.cos(t) + m * np.sin(t)                         # a turn by t, as m m = -1 for single ones
    bad = [t for t in turns if abs(M @ t - t @ M).max() > 1e-9]; x = bad[0]
    y = next(t for t in bad if 1e-9 < abs(x @ t - t @ x).max())
    loop = g(x, .7) @ g(y, .4) @ g(x, -.7) @ g(y, -.4)
    print("\nA loop of two unwanted turns and back: undone by itself:", np.allclose(g(x, .7) @ g(x, -.7), np.eye(DIM)))
    step = x @ y - y @ x
    print("  small such loops leave a turn that", "keeps" if abs(M @ step - step @ M).max() < 1e-9 else "breaks", "matter apart from antimatter")

    R = {0b00000: "right neutrino", 0b11000: "right electron"}
    for s, n in R.items(): assert name(s) in n
    print("\nWhat do sets of turns look like that hold the 12 and are closed under joining?")
    print("  turns   separate groups        matter kept   right neutrino   right electron stays itself")
    seen = []
    for k in range(len(rest) + 1):
        for c in itertools.combinations(rest, k):
            v = close(np.concatenate([twelve, *c]))
            if any(len(v) == len(w) and len(span(np.concatenate([v, w]))) == len(v) for w in seen): continue
            seen.append(v)
    for v in sorted(seen, key=len):
        ms = matrices(v); stays = lambda s: all(abs(np.delete(m[:, s], s)).max() < 1e-9 for m in ms); still = all(abs(m[:, 0]).max() < 1e-9 for m in ms)
        gr = str(parts(v)[1]) if len(v) <= 24 else "-"
        print(f"   {len(v):3}    {gr:22} {'yes' if keepsM(v) else 'no':12}  {'stays, unturned' if still else 'stays, turned' if stays(0) else 'changes':15}  {'yes' if stays(0b11000) else 'no'}")

    print("\nAsk only what may stand alone:")
    lone = [s for s in range(DIM) if not any(bits(s)[:3])]
    for text, fx, st in [("right neutrino and right electron stay themselves", (own(0), own(0b11000)), ()),
                         ("the same, and the neutrino is not turned at all", (own(0b11000),), (nothing,)),
                         ("neither is turned at all", (), (nothing, unit(0b11000))),
                         ("no half of electron or neutrino is turned at all", (), tuple(unit(s) for s in lone))]:
        v = keep(fx, st); print(f"  {text}: {len(v)} turns, groups of {parts(v)[1]}, nature's 12: {same(v)}, matter kept: {keepsM(v)}")
    print("\nAnd other pairs of single states in place of those two (first not turned, second stays itself):")
    tally = {}
    for s in range(DIM):
        for t in range(s + 1, DIM):
            if (sum(bits(s)) - sum(bits(t))) % 2: continue
            v = keep((own(t),), (unit(s),)); d = bin(s ^ t).count("1"); tally.setdefault((d, len(v)), 0); tally[d, len(v)] += 1
    for (d, n), c in sorted(tally.items()): print(f"  states that differ in {d} pairs: {n} turns ({c} choices)")

if __name__ == "__main__": main()
