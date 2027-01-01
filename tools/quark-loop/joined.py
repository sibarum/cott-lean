"""Every small graph that can hold the pair, with one copy at each place of a grid: held or empty when cold?

Cold, each state only trembles, and its room is 1/sqrt(det) of its stiffness, averaged over all waves on the grid.
A state that can move with no cost at all (flat) has more room than one that cannot.   python joined.py
"""
import numpy as np, collections, itertools, sys, io, contextlib, time
from multiprocessing import Pool
import hold, search


ALL = "all" in sys.argv                                      # join every port to its neighbours, not only x


def stiffness(graph, z):
    """z: complex values by name, 0 = x, 1 = y = mirror of x. Real directions: x, then the ports that are not x or y."""
    V = len(z); J = np.zeros((2 * len(graph[0]), 2 * (V - 1)))
    for i, (t, (a, b, c)) in enumerate(zip(*graph)):
        for v, w in ((a, z[b] if t else 1), (b, z[a] if t else 1), (c, -1)):
            col = 0 if v < 2 else 2 * (v - 1); im = -1 if v == 1 else 1
            J[2 * i:2 * i + 2, col] += (np.real(w), np.imag(w))
            J[2 * i:2 * i + 2, col + 1] += (-im * np.imag(w), im * np.real(w))
    return J


def off(graph, z): return np.array([(z[a] * z[b] if t else z[a] + z[b]) - z[c] for t, (a, b, c) in zip(*graph)])


def settle(graph, V, rng, empty, size=None):
    z = 1.3 * (rng.normal(size=V) + 1j * rng.normal(size=V))
    if empty: z[0] = 0
    if size: z[0] = np.sqrt(size)
    if size or rng.random() < .5: z = z.real + 0j
    for v in range(2, V):
        if rng.random() < .25: z[v] = 0
    for _ in range(80):
        z[1] = np.conj(z[0]); r = off(graph, z); J = stiffness(graph, z)
        d = np.linalg.pinv(J, rcond=1e-9) @ np.stack([r.real, r.imag], 1).ravel()
        d = d * min(1, 1 / max(abs(d).max(), 1e-30))
        z[0] -= d[0] + 1j * d[1]; z[2:] -= d[2::2] + 1j * d[3::2]
    z[1] = np.conj(z[0])
    return z if abs(off(graph, z)).max() < 1e-9 and abs(z).max() < 1e3 else None


def waves(dim, n=24):
    k = (np.arange(n) + .5) * 2 * np.pi / n; e = 2 - 2 * np.cos(k); tot = e
    for _ in range(dim - 1): tot = np.add.outer(tot, e).ravel()
    h, edge = np.histogram(tot, 400); mid = (edge[1:] + edge[:-1]) / 2
    return mid[h > 0], h[h > 0] / h.sum()


def room(graph, z, k, W):
    J = stiffness(graph, z); H = J.T @ J; P = np.eye(len(H)) if ALL else np.diag([1., 1.] + [0.] * (len(H) - 2))
    flat = int((np.linalg.eigvalsh(H + P) < 1e-7).sum()); K, w = W
    ev = np.linalg.eigvalsh(H[None] + k * K[:, None, None] * P)[:, flat:]
    return flat, round(float(-.5 * (w * np.log(np.maximum(ev, 1e-12)).sum(1)).sum()), 5)


def judge(graph):
    V = 1 + max(2, 1 + max(max(r) for r in graph[1])) - 1; rng = np.random.default_rng(3)
    states = [np.zeros(V, complex)] + [z for i in range(150) if (z := settle(graph, V, rng, i % 2)) is not None]
    states += [z for s in (.25, .5, 1, 2, 4) for i in range(12) if (z := settle(graph, V, rng, 0, s)) is not None]
    res = {}
    for dim in (3, 4):
        W = waves(dim, 24 if dim == 3 else 14)
        for k in (1., .1, .01, .001):
            best = {}
            for z in states:
                if abs(z[0]) < 1e-5: kind = "empty"
                elif abs(z[0]) < .05: continue
                else:
                    J = stiffness(graph, z); ph = z[0] / abs(z[0]); d = np.zeros(J.shape[1]); d[0], d[1] = ph.real, ph.imag
                    U, s, Vt = np.linalg.svd(J); null = Vt[(s > 1e-7).sum():]
                    kind = "no fixed size" if len(null) and np.linalg.norm(null @ d) > 1e-6 else "held"
                r = room(graph, z, k, W)
                if kind not in best or r > best[kind][:2]: best[kind] = r + (round(abs(z[0]) ** 2, 3),)
            win = max(best, key=lambda q: best[q])
            res[dim, k] = (win, best)
    return graph, res


if __name__ == "__main__":
    t = time.time()
    with Pool(14) as pool:
        with contextlib.redirect_stdout(io.StringIO()):
            for n in (2, 3): hold.find(pool, n)
        graphs = hold.KEPT[2] + hold.KEPT[3]; out = pool.map(judge, graphs, chunksize=2)
    print(f"{len(graphs)} graphs of two or three nodes that can hold the size of the pair. Which state has most room, cold and joined?")
    for dim in (3, 4):
        print(f"\n{dim}D     held   empty   no fixed size")
        for k in (1., .1, .01, .001):
            c = collections.Counter(r[dim, k][0] for _, r in out); print(f"  k = {k:<6} {c['held']:4}   {c['empty']:5}   {c['no fixed size']:5}")
    print("\nThe two-node graphs, 3D, as (flat directions, log of the room for each place, size):")
    for g, r in out[:len(hold.KEPT[2])]:
        print("  ", search.show(g, ["x", "y", "p", "q"]), "  ", "; ".join(f"k = {k}: {r[3, k][0]}" for k in (1., .01)), "  ", r[3, 1.][1])
    good = [(g, r) for g, r in out if r[3, 1.][0] == "held" or r[4, 1.][0] == "held"]
    print(f"\nHeld wins at k = 1: {len(good)}")
    for g, r in good[:30]: print("  ", search.show(g, ["x", "y", "p", "q", "r"]), "  ", r[3, 1.][1])
    print(f"\n{time.time() - t:.0f} s")
