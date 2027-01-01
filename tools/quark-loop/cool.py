"""A second check on hold.py: the pair really jiggles, in small random steps, and is cooled.   python cool.py

Every port is a complex number, and y is the mirror of x. A step is kept or refused by the usual rule (Metropolis), so
the weight is exp(-mismatch/T). 20,000 separate copies. "Held" means that x y is above one half.
"""
import numpy as np, time
from multiprocessing import Pool

GRAPHS = {
    "x y = p, p x = x": lambda x, p: abs(abs(x) ** 2 - p) ** 2 + abs(p * x - x) ** 2,
    "x x = p, p y = x": lambda x, p: abs(x * x - p) ** 2 + abs(p * x.conj() - x) ** 2,
    "x y = p, p p = p": lambda x, p: abs(abs(x) ** 2 - p) ** 2 + abs(p * p - p) ** 2,
}


def walk(name, start, temps, per, seed, n=20000):
    f = GRAPHS[name]; rng = np.random.default_rng(seed)
    c = lambda: rng.normal(size=n) + 1j * rng.normal(size=n)
    x = np.full(n, start, complex); p = np.full(n, start, complex); e = f(x, p); out = []
    for T in temps:
        share = []
        for i in range(per):
            a = .6 * np.sqrt(T); k = (1, a)[i % 2]                       # large and small steps in turn
            x2, p2 = x + k * a * c() if k != 1 else x + .5 * a * c(), p + a * .5 * c()
            if i % 10 == 0: x2, p2 = c(), None                           # now and then, a jump anywhere
            if p2 is None: p2 = abs(x2) ** 2 + np.sqrt(T) * c() if name[2] == "y" else x2 * x2 + np.sqrt(T) * c()
            e2 = f(x2, p2); dq = 0
            if i % 10 == 0:                                              # the jump is not even-handed: correct for that
                top = lambda q: abs(q) ** 2 if name[2] == "y" else q * q
                lq = lambda q, r: -abs(q) ** 2 / 2 - abs(r - top(q)) ** 2 / (2 * T)
                dq = lq(x, p) - lq(x2, p2)
            keep = np.log(rng.random(n)) < (e - e2) / T + dq
            x, p, e = np.where(keep, x2, x), np.where(keep, p2, p), np.where(keep, e2, e)
            if i > per // 2: share.append((abs(x) ** 2 > .5).mean())
        out.append(np.mean(share))
    return out


def no_jump(name, temps, per, seed, n=20000):
    """Only small steps, so that a copy can get stuck. Starts empty."""
    f = GRAPHS[name]; rng = np.random.default_rng(seed); c = lambda: rng.normal(size=n) + 1j * rng.normal(size=n)
    x = np.zeros(n, complex); p = np.zeros(n, complex); e = f(x, p)
    for T in temps:
        for _ in range(per):
            a = .5 * np.sqrt(T); x2, p2 = x + a * c(), p + a * c(); e2 = f(x2, p2)
            k = np.log(rng.random(n)) < (e - e2) / T; x, p, e = np.where(k, x2, x), np.where(k, p2, p), np.where(k, e2, e)
    return (abs(x) ** 2 > .5).mean()


def job(a): return globals()[a[0]](*a[1:])


if __name__ == "__main__":
    t = time.time(); temps = [.03, .01, .003, .001]; names = list(GRAPHS)
    jobs = [("walk", nm, s, temps, 6000, 10 * i + s) for i, nm in enumerate(names) for s in (0, 1)]
    jobs += [("no_jump", nm, list(np.geomspace(.3, .001, 25)), per, 77 + i) for i, nm in enumerate(names) for per in (4, 40, 400)]
    with Pool(12) as pool: r = pool.map(job, jobs, chunksize=1)
    print("Share held, with jumps allowed, so that it forgets its start.       T =", *temps)
    for j, v in zip(jobs[:6], r): print(f"  {j[1]}, started {'held ' if j[2] else 'empty'}:  ", "  ".join(f"{a:.3f}" for a in v))
    print("\nOnly small steps, started empty and cooled from 0.3 to 0.001. Share that ends held:\n" + " " * 22 + "fast   10 times slower   100 times slower")
    for i, nm in enumerate(names): print(f"  {nm}:   " + "         ".join(f"{v:.3f}" for v in r[6 + 3 * i: 9 + 3 * i]))
    print(f"\n{time.time() - t:.0f} s")
