"""Many pairs, joined to their neighbours. Half of the grid starts held and half empty: who takes over?  python grid.py

The graph at each place is x y = p, p x = x with y the mirror of x. p stands alone, so it is summed exactly: with
s = |x|^2 it leaves the mismatch s (s-1)^2/(1+s) and a factor 1/(1+s).
Links: "set" has every turn U = 1; "free" lets each link take any turn (also summed exactly).
"""
import numpy as np, sys, time
from multiprocessing import Pool
from scipy.special import i0e


def run(a):
    dim, kind, k, T, sweeps, start, seed = a
    shape = (24, 12, 12) if dim == 3 else (16, 6, 6, 6)
    rng = np.random.default_rng(seed); n = int(np.prod(shape))
    site = np.arange(n).reshape(shape); par = sum(np.indices(shape)) % 2
    near = np.stack([np.roll(site, d, ax) for ax in range(dim) for d in (1, -1)], -1)
    halves = [(site[par == c], near[par == c]) for c in (0, 1)]
    x = np.zeros(shape, complex)
    if start == "half": x[:shape[0] // 2] = 1
    if start == "held": x[:] = 1
    x = x.ravel()
    def cost(z, nb):
        s = abs(z) ** 2; e = s * (s - 1) ** 2 / (1 + s) / T + np.log1p(s)
        if kind == "set": return e + k * (abs(z[:, None] - nb) ** 2).sum(1) / T
        r, q = abs(z)[:, None], abs(nb)
        return e + (k * (r - q) ** 2 / T - np.log(i0e(2 * k * r * q / T))).sum(1)
    step = .9 * np.sqrt(T / (1 + 2 * dim * k)); tail = []; track = []
    for t in range(sweeps):
        for me, nb in halves:
            z = x[me]; nbx = x[nb]; old = cost(z, nbx)
            for h in range(3):
                mid = nbx.mean(1) if h == 2 and kind == "set" else None
                new = (2 * mid - z if mid is not None else
                       z + step * (1, 3)[h % 2] * (rng.normal(size=z.size) + 1j * rng.normal(size=z.size)))
                c = cost(new, nbx); ok = np.log(rng.random(z.size)) < old - c
                z = np.where(ok, new, z); old = np.where(ok, c, old)
            x[me] = z
        if t % (sweeps // 20) == 0: track.append((abs(x) ** 2 > .5).mean())
        if t >= sweeps * 3 // 4: tail.append((abs(x) ** 2 > .5).mean())
    return np.mean(tail), track


if __name__ == "__main__":
    t0 = time.time(); S = int(sys.argv[1]) if len(sys.argv) > 1 else 2500
    ks = [0., .003, .01, .03, .1, .3, 1.]
    jobs = [(d, kind, k, T, S, st, i) for i, (d, kind, k, T, st) in enumerate(
        (d, kind, k, T, st) for d in (3, 4) for kind in ("set", "free") for T in (.05, .02) for k in ks for st in ("empty", "half", "held"))]
    with Pool(14) as pool: res = dict(zip([j[:4] + (j[5],) for j in jobs], pool.map(run, jobs, chunksize=1)))
    print("Share of places held at the end, when the grid started empty / half and half / held")
    for d in (3, 4):
        for kind in ("set", "free"):
            for T in (.05, .02):
                print(f"\n{d}D, links {kind}, T = {T}")
                for k in ks: print(f"   k = {k:<6}", "   ".join(f"{res[d, kind, k, T, s][0]:.2f}" for s in ("empty", "half", "held")))
    print("\nk = 1, half and half, over time:")
    for d in (3, 4):
        for kind in ("set", "free"): print(f"  {d}D {kind:5} T = 0.05:", " ".join(f"{v:.2f}" for v in res[d, kind, 1., .05, "half"][1]))
    print(f"\n{time.time() - t0:.0f} s")
