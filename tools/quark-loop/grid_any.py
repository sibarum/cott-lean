"""Like grid.py, for any graph, with every port at every place followed.   python grid_any.py

Half of a 3D grid starts held and half empty. All link turns are set to 1, k = 1. Who takes over?
"""
import numpy as np, time, sys
from multiprocessing import Pool
from scipy.special import i0e

# ports other than x, mismatch, value of the ports when held, and the lead of held by the count of joined.py
GRAPHS = {
    "p + p = q, x y = q, p q = p": (2, lambda x, z: abs(2 * z[0] - z[1]) ** 2 + abs(abs(x) ** 2 - z[1]) ** 2 + abs(z[0] * z[1] - z[0]) ** 2, (.5, 1)),
    "x y = p, p x = x": (1, lambda x, z: abs(abs(x) ** 2 - z[0]) ** 2 + abs(z[0] * x - x) ** 2, (1,)),
    "x y = p, p q = q": (2, lambda x, z: abs(abs(x) ** 2 - z[0]) ** 2 + abs(z[0] * z[1] - z[1]) ** 2, (1, 0)),
    "x y = p, p q = q, q r = r": (3, lambda x, z: abs(abs(x) ** 2 - z[0]) ** 2 + abs(z[0] * z[1] - z[1]) ** 2 + abs(z[1] * z[2] - z[2]) ** 2, (1, 1, 0)),
}


def run(a):
    name, T, every, sweeps, seed = a[:5]; start = a[5] if len(a) > 5 else .5; m, f, held = GRAPHS[name]
    shape = (24, 12, 12); rng = np.random.default_rng(seed); n = int(np.prod(shape))
    site = np.arange(n).reshape(shape); par = sum(np.indices(shape)) % 2
    near = np.stack([np.roll(site, d, ax) for ax in range(3) for d in (1, -1)], -1)
    halves = [(site[par == c], near[par == c]) for c in (0, 1)]
    w = np.zeros((m + 1,) + shape, complex)
    for i, v in enumerate((1,) + held): w[i, :int(shape[0] * start)] = v
    w = w.reshape(m + 1, n); track, sizes = [], []
    c = lambda q: rng.normal(size=q) + 1j * rng.normal(size=q)
    for t in range(sweeps):
        for me, nb in halves:
            here = w[:, me]; old = f(here[0], here[1:]) / T
            for h in range(2):
                for i in range(m + 1):
                    joined = i == 0 or every is True
                    step = np.sqrt(T / (7 if joined else 1)) * (.8, 2)[h]
                    new = here.copy(); new[i] += step * c(len(me))
                    e = f(new[0], new[1:]) / T; d = e - old
                    if joined and every == "free":                     # each link may take any turn: summed exactly
                        r = abs(w[i][nb]); u, v = abs(new[i])[:, None], abs(here[i])[:, None]
                        d = d + (((u - r) ** 2 - (v - r) ** 2) / T - np.log(i0e(2 * u * r / T)) + np.log(i0e(2 * v * r / T))).sum(1)
                    elif joined: far = w[i][nb]; d = d + ((abs(new[i][:, None] - far) ** 2).sum(1) - (abs(here[i][:, None] - far) ** 2).sum(1)) / T
                    ok = np.log(rng.random(len(me))) < -d
                    here[i] = np.where(ok, new[i], here[i]); old = np.where(ok, e, old)
            w[:, me] = here
        if t % (sweeps // 12) == 0 or t == sweeps - 1: track.append((abs(w[0]) ** 2 > .5).mean()); sizes.append((abs(w[0]) ** 2).mean())
    return track, sizes


if __name__ == "__main__":
    t = time.time(); S = int(sys.argv[1]) if len(sys.argv) > 1 else 5000
    jobs = [(nm, T, ev, S, 5 + i) for nm in list(GRAPHS)[:3] for ev in (False, True) for T in (.06, .04) for i in (0, 1) if ev or "p q = q" not in nm]
    if "free" in sys.argv:
        print("Only x joined, and every link free to take any turn. Share with x y above 1/2")
        jobs = [(nm, T, "free", S, 31, st) for nm in list(GRAPHS)[:1] for T in (.06, .04, .02) for st in (0, .5, 1)]
        with Pool(9) as pool: out = pool.map(run, jobs, chunksize=1)
        for j, (tr, sz) in zip(jobs, out): print(f"  {j[0]} T = {j[1]} start {('empty', 'half', 'held')[int(2 * j[5])]:5}:", " ".join(f"{v:.2f}" for v in tr))
        sys.exit()
    if "starts" in sys.argv:
        jobs = [(nm, T, True, S, 9 + i, st) for i, nm in enumerate(list(GRAPHS)[2:]) for T in (.04, .02, .01) for st in (0, .5, 1)]
    with Pool(14) as pool: out = pool.map(run, jobs, chunksize=1)
    if "starts" in sys.argv:
        print("Every port joined. Mean size x y from start to end")
        for j, (tr, sz) in zip(jobs, out): print(f"  {j[0]:26} T = {j[1]:<4} start {('empty', 'half', 'held')[int(2 * j[5])]:5}:", " ".join(f"{v:.2f}" for v in sz))
        print(f"\n{time.time() - t:.0f} s"); sys.exit()
    print("Share of places with x y above 1/2, from start to end")
    for j, (tr, sz) in zip(jobs, out):
        print(f"  {j[0]:29} T = {j[1]}  {'all ports' if j[2] else 'x only   '} joined:", " ".join(f"{v:.2f}" for v in tr), f"   mean size {sz[-1]:.2f}")
    print(f"\n{time.time() - t:.0f} s")
