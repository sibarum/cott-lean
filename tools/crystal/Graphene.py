"""
Electrons on a hexagon grid: hops, and nothing else. Run: python Graphene.py > graphene-results.txt     (well under a minute)

One rule. Every node holds a number. Energy times that number is the sum of the numbers at its three neighbours, each turned by its link. Energies are counted in hops (t).
The grid has two kinds of node, A and B, and a hop always goes from one kind to the other. No two electrons share a state, and with one electron for each node the lower half of
the states is full. Electrons do not repel each other here.

Two things can be added, one at a time:
  m   A nodes cost m more, B nodes m less.
  w   a hop to the next node of the same kind, w long, turned by a quarter: one way round a hexagon for A and the other way for B (Haldane, 1988). It adds no field.

Expected, written before the first run. All of it is known physics:
 1. Near two places in the grid's momenta, K and K', energy^2 = (v p)^2 + m^2 with v = sqrt(3)/2 per step. So A and B act as two halves and the difference between them as a mass.
 2. Without m the energies near 0 get rare and there is no gap. With m there is a gap of 2 m. A square grid has many states at 0: a metal.
 3. Once round K gives -1, as three balanced links do in AlgebraicPhysics/Star.lean. With m it is a turn by pi (1 - m / energy) instead, so the -1 needs that no mass is there.
 4. A field is a turn round each hexagon, phi of a whole one. Levels at +-sqrt(2 pi sqrt(3) n phi), n = 0, 1, 2, ..., one of them at exactly 0. On a square grid: evenly spaced, n + 1/2.
    The missing 1/2 is the -1 of part 3.
 5. With w, a gap too, of 6 sqrt(3) w. But a whole number is 1 with it and 0 with m, and it changes only where the gap closes, at m = 3 sqrt(3) w. Where it is 1, each edge has one
    line of states right through the gap. A rough crystal does not change that.
Against the sketch: no mass from the difference between A and B, or a sign round K that is not -1.

Compared with graphene: t = 2.8 eV and 0.246 nm from a node to the next of its kind, both from memory of published values. Then the speed near K should be close to 10^6 m/s.
"""
import numpy as np
rng = np.random.default_rng(12)
R3, W0 = np.sqrt(3), 3 * np.sqrt(3)
K = np.array([2 * np.pi / 3, -2 * np.pi / 3])                       # as turns for one step along each of the two directions
STEP = np.array([[1, 0], [.5, R3 / 2]])                             # those two directions, 1 long


def hop(k): return 1 + np.exp(-1j * k[0]) + np.exp(-1j * k[1])
def differ(k, m, w): return m + 2 * w * (np.sin(k[0]) - np.sin(k[1]) - np.sin(k[0] - k[1]))
def H(k, m=0., w=0.): f, d = hop(k), differ(k, m, w); return np.array([[d, f], [np.conj(f), -d]])
def turns(p): return STEP @ np.asarray(p)                            # a momentum in the plane, as turns


def halves():
    print("1. Near K: energy^2 against (v p)^2 + m^2, v = sqrt(3)/2")
    for m in (0, .05, .2):
        for p in (.02, .1, .3):
            e = [np.linalg.eigvalsh(H(K + turns([p * np.cos(a), p * np.sin(a)]), m))[1] for a in np.linspace(0, 2 * np.pi, 12, endpoint=False)]
            print(f"   m = {m:.2f}  p = {p:.2f}   energy {np.mean(e):.5f}, by direction {min(e):.5f} to {max(e):.5f}   expected {np.hypot(R3 / 2 * p, m):.5f}")
    v = 2.8 * .246e-9 * R3 / 2 / 6.582e-16
    print(f"   speed in graphene: {v:.2e} m/s")
    e, x = np.linalg.eigh(H(K, .2)); print("   at K with m = 0.20 the two states are", " and ".join(f"{abs(x[0, i])**2:.0%} on A" for i in (0, 1)))
    e, x = np.linalg.eigh(H(K + turns([.02, 0]), 0)); print("   next to K without m they are", " and ".join(f"{abs(x[0, i])**2:.0%} on A" for i in (0, 1)))


def filling():
    n = 900; a = (np.arange(n) + .37) * 2 * np.pi / n; k = np.meshgrid(a, a, indexing='ij'); f = np.abs(hop(k))
    print("\n2. Half full. Share of all states within an energy of 0, and the gap")
    print("   within           0.05     0.10     0.20      gap")
    for name, e in (("hexagons", np.r_[f, -f]), ("hexagons, m = 0.2", np.r_[np.hypot(f, .2), -np.hypot(f, .2)]), ("squares", 2 * np.cos(k[0]) + 2 * np.cos(k[1]))):
        g = e[e > 0].min() - e[e < 0].max()
        print(f"   {name:18s}" + "".join(f"{np.mean(np.abs(e) < d):8.4f} " for d in (.05, .1, .2)) + f"  {g:.3f}")
    print("   (the hexagons' own gap is only the spacing of the momenta tried)")


def once_round():
    print("\n3. Once round K: the lower state compared with itself, step by step, as in Star.lean")
    for m in (0, .02, .1):
        for r in (.05, .15):
            s = [np.linalg.eigh(H(K + turns([r * np.cos(a), r * np.sin(a)]), m))[1][:, 0] for a in np.linspace(0, 2 * np.pi, 400, endpoint=False)]
            z = 1
            for i in range(400):
                q = np.vdot(s[i], s[(i + 1) % 400]); z *= q / abs(q)
            e = np.hypot(R3 / 2 * r, m)
            print(f"   m = {m:.2f}, circle {r:.2f}: {z.real:+.4f} {z.imag:+.4f} i, a turn by {abs(np.angle(z)) / np.pi:.4f} of a half turn   expected {1 - m / e:.4f}")
    for r in (.15, .001):
        s = [np.linalg.eigh(H(K + turns([r * np.cos(a), r * np.sin(a)])))[1][:, 0] for a in (0, 2 * np.pi / 3, 4 * np.pi / 3)]
        z = np.vdot(s[0], s[1]) * np.vdot(s[1], s[2]) * np.vdot(s[2], s[0]); print(f"   only three places, a third of the way round each, circle {r}: {z.real:+.4f} {z.imag:+.4f} i   Star.lean: -1/8 = -0.1250")


def field():
    q = 240; phi = 1 / q; print(f"\n4. A field of 1/{q} of a whole turn round each hexagon, and round each square")
    low, sq = [], []
    for k in np.linspace(0, 2 * np.pi / q, 5):
        h = np.zeros((2 * q, 2 * q), complex); s = np.zeros((q, q), complex)
        for i in range(q):
            a, b = 2 * i, 2 * i + 1; h[a, b] += 1 + np.exp(-1j * (k + 2 * np.pi * phi * i)); h[a, (b - 2) % (2 * q)] += 1
            s[i, i] = 2 * np.cos(k + 2 * np.pi * phi * i); s[i, (i + 1) % q] += 1; s[(i + 1) % q, i] += 1
        e = np.linalg.eigvalsh(h + h.conj().T); low.append(e); sq.append(4 - np.linalg.eigvalsh(s)[::-1])
    e = np.mean(low, 0); print("   hexagons, two of each (K and K'):")
    for n in range(5): i = q + 2 * n; print(f"     n = {n}: {abs(e[i - 1:i + 1]).mean():.5f}, spread {np.ptp([x[i - 1:i + 1] for x in np.abs(low)]):.0e}   expected {np.sqrt(2 * np.pi * R3 * n * phi):.5f}")
    print("   squares, from the lowest:")
    for n in range(4): print(f"     n = {n}: {np.mean([x[n] for x in sq]):.5f}   expected {4 * np.pi * phi * (n + .5):.5f}")


def whole(m, w, n=60):
    """The turns of the lower state round small squares of momenta, added up over all of them, in whole turns."""
    a = np.arange(n) * 2 * np.pi / n; s = np.array([[np.linalg.eigh(H((x, y), m, w))[1][:, 0] for y in a] for x in a])
    u, v = (np.einsum('ijk,ijk->ij', s.conj(), np.roll(s, -1, d)) for d in (0, 1)); return np.angle(u * np.roll(v, -1, 0) * np.roll(u, -1, 1).conj() * v.conj()).sum() / 2 / np.pi


def strip(k, m, w, wide, joined=False):
    """A ribbon: endless one way, with an edge on each side, or with its two edges joined."""
    h = np.zeros((2 * wide, 2 * wide), complex)
    for i in range(wide):
        a, b = 2 * i, 2 * i + 1; h[a, a] = m / 2 + w * np.sin(k); h[b, b] = -m / 2 - w * np.sin(k); h[a, b] = 1 + np.exp(-1j * k)
        if i or joined: h[a, (b - 2) % (2 * wide)] += 1
        if i + 1 < wide or joined:                                            # to the next of the same kind: along the first direction, and along the first less the second
            g = 1j * w * (1 - np.exp(-1j * k))
            h[a, (a + 2) % (2 * wide)] += g; h[b, (b + 2) % (2 * wide)] -= g
    return h + h.conj().T


def edges():
    w = .1; print(f"\n5. With w = {w}: the gap closes at m = {W0 * w:.4f} if all is as expected")
    a = np.arange(240) * 2 * np.pi / 240; k = np.meshgrid(a, a, indexing='ij'); f = np.abs(hop(k))
    wide = 40; ks = np.linspace(0, 2 * np.pi, 601)
    ref = np.sort(np.concatenate([np.linalg.eigvalsh(H((.7, 2 * np.pi * j / wide), .3, w)) for j in range(wide)]))
    print(f"   a ribbon with its edges joined against the endless grid: off by {np.abs(np.linalg.eigvalsh(strip(.7, .3, w, wide, True)) - ref).max():.1e}")
    print("   m        gap inside   whole number   lines through the gap at one edge, at the other")
    for m in (0, .2, .4, W0 * w, .65, .9):
        g = 2 * np.hypot(f, differ(k, m, w)).min(); c = f'{round(whole(m, w), 4) + 0:+.4f}' if abs(m - W0 * w) > 1e-9 else 'none'; count = [0, 0]
        if g > .01:
            last = None
            for x in ks:
                e, s = np.linalg.eigh(strip(x, m, w, wide)); i = wide; side = [(np.abs(s[:wide, j]) ** 2).sum() for j in (i - 1, i)]
                now = {0: None, 1: None}
                for j, z in zip((i - 1, i), side):
                    if abs(e[j]) < g / 2: now[0 if z > .5 else 1] = np.sign(e[j])
                if last:
                    for t in (0, 1):
                        if now[t] and last[t] and now[t] != last[t]: count[t] += 1
                last = now
        print(f"   {m:.4f}   {g:8.4f}   {c:>10s}      {'-' if g <= .01 else str(count[0]) + ', ' + str(count[1])}")


def patch(n, m, w, rough, open_, seed, rename=False):
    """n by n cells in space. rough: every node has an energy of its own, at random up to that size."""
    r = np.random.default_rng(seed); N = 2 * n * n; h = np.zeros((N, N), complex); at = lambda i, j, s: 2 * (i % n * n + j % n) + s
    def put(i, j, s, di, dj, t, z):
        if open_ and not (0 <= i + di < n and 0 <= j + dj < n): return
        h[at(i, j, s), at(i + di, j + dj, t)] += z
    for i in range(n):
        for j in range(n):
            for d in ((0, 0), (-1, 0), (0, -1)): put(i, j, 0, *d, 1, 1)
            for s, c in ((0, -1j * w), (1, 1j * w)):
                for d in ((1, 0), (0, -1), (-1, 1)): put(i, j, s, *d, s, c)
    h = h + h.conj().T; v = rough * (2 * r.random(N) - 1); h += np.diag(v + m * np.where(np.arange(N) % 2, -1, 1))
    if rename: u = np.exp(2j * np.pi * r.random(N)); h = u[:, None] * h * u.conj()
    return h


def rough():
    n, w = 16, .1; print(f"\n6. The same in a rough crystal, {n} by {n} cells, w = {w}, each node with a random energy up to the size given")
    ref = np.sort(np.concatenate([np.linalg.eigvalsh(H((2 * np.pi * i / n, 2 * np.pi * j / n), .3, w)) for i in range(n) for j in range(n)]))
    print(f"   the crystal in space against the one in momenta: off by {np.abs(np.linalg.eigvalsh(patch(n, .3, w, 0, False, 0)) - ref).max():.1e};  renaming every node: "
          f"{np.abs(np.linalg.eigvalsh(patch(n, .3, w, .3, False, 5)) - np.linalg.eigvalsh(patch(n, .3, w, .3, False, 5, True))).max():.1e}")
    c = np.repeat(np.arange(n * n), 2); X, Y = np.exp(2j * np.pi * (c // n) / n), np.exp(2j * np.pi * (c % n) / n)
    big = 24; d = np.repeat(np.arange(big * big), 2); i, j = d // big, d % big; rim = (np.minimum(np.minimum(i, big - 1 - i), np.minimum(j, big - 1 - j)) < 3)
    print("   m     rough   whole number, from the filled states in 6 crystals      cut out, 24 by 24: states within 0.15 of 0, and how much of them is within 3 cells of the edge")
    for m, z in ((0, 0), (0, .5), (0, 1.), (.9, 0), (.9, .5)):
        whole_ = []
        for s in range(6 if z else 1):
            e, x = np.linalg.eigh(patch(n, m, w, z, False, s)); f = x[:, :n * n]; a, b = f.conj().T @ (X[:, None] * f), f.conj().T @ (Y[:, None] * f)
            whole_.append(np.angle(np.linalg.eigvals(a @ b @ a.conj().T @ b.conj().T)).sum() / 2 / np.pi)
        e, x = np.linalg.eigh(patch(big, m, w, z, True, 0)); near = np.abs(e) < .15
        print(f"   {m:.1f}   {z:.1f}     " + f"{' '.join(f'{v:+.2f}' for v in whole_):48s}" + f"{near.sum():4d}   {(np.abs(x[rim][:, near]) ** 2).sum() / near.sum():.0%}" if near.any() else f"   {m:.1f}   {z:.1f}     {' '.join(f'{v:+.2f}' for v in whole_):48s}   0")
    print(f"   (the edge strip is {rim.mean():.0%} of the cut-out crystal)")


if __name__ == '__main__':
    halves(); filling(); once_round(); field(); edges(); rough()
