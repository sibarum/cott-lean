"""Five pairs of ports: which states are there, and what are they?   python family.py      (exact, whole numbers)"""
import itertools, collections, random
from fractions import Fraction as F
import numpy as np

N = 5; DIM = 2 ** N
def port(k):
    """a_k fills pair k. The sign counts the filled pairs before it, so that different ports change sign when swapped."""
    m = np.zeros((DIM, DIM), int)
    for s in range(DIM):
        if not s >> k & 1: m[s | 1 << k, s] = (-1) ** bin(s & ((1 << k) - 1)).count("1")
    return m
a = [port(k) for k in range(N)]; b = [m.T for m in a]; one = np.eye(DIM, dtype=int)
com = lambda x, y: x @ y - y @ x
anti = lambda x, y: x @ y + y @ x
bits = lambda s: [s >> k & 1 for k in range(N)]

def main():
    assert all((anti(a[i], a[j]) == 0).all() and (anti(a[i], b[j]) == (i == j) * one).all() for i in range(N) for j in range(N))
    print("The rules of the pairs hold.\n")
    q = [F(1, 3)] * 3 + [F(-1), F(0)]                                    # charge of each filled pair
    Q3 = sum(int(3 * q[k]) * a[k] @ b[k] for k in range(N))              # three times the charge, as a matrix
    weak = [a[3] @ b[4], a[4] @ b[3]]; strong = [a[i] @ b[j] for i in range(3) for j in range(3) if i != j]
    mass = a[4] + b[4]; side = np.diag([(-1) ** sum(bits(s)) for s in range(DIM)])
    acts = lambda ms, s: any(m[:, s].any() for m in ms)

    print("charge  ports  leftover turn  weak turns act   states   which")
    name = {(F(0), 0): "neutrino", (F(-1), 0): "electron", (F(2, 3), 2): "up", (F(-1, 3), 2): "down",
            (F(0), 3): "antineutrino", (F(1), 3): "antielectron", (F(-2, 3), 1): "antiup", (F(1, 3), 1): "antidown"}
    rows = collections.defaultdict(list); left = collections.Counter()
    for s in range(DIM):
        f = bits(s); c = sum(q[k] for k in range(N) if f[k]); n = sum(f[:3])
        assert Q3[s, s] == 3 * c
        rows[name[c, n], c, n, acts(weak, s), side[s, s]].append(s)
        assert acts(strong, s) == (n in (1, 2))
        assert acts(weak, s) == ((f[3] + f[4]) % 2 == 1)
    for (nm, c, n, w, sd), ss in sorted(rows.items(), key=lambda r: (r[0][2] % 2, r[0][2], r[0][1], r[0][3])):
        print(f"{str(c):>5}     {3 if n in (1, 2) else 1}        {n % 3}/3           {'yes' if w else 'no ':3}            {len(ss)}      {nm}, {'even' if sd > 0 else 'odd'} side")
    print(f"\n{DIM} states: 4 kinds, their opposites, each with two halves, quarks in 3 ports: 2 x 2 x (1 + 1 + 3 + 3) =", 2 * 2 * 8)

    print("\nMass pair = pair 5:")
    print("  keeps the charge:", not com(mass, Q3).any(), "   keeps the strong turns:", all(not com(mass, m).any() for m in strong))
    print("  flips the side:", not anti(mass, side).any(), "   its square is 1:", (mass @ mass == one).all())
    ok = all(acts(weak, s) != acts(weak, int(np.nonzero(mass[:, s])[0][0])) for s in range(DIM))
    print("  always joins a half that weak turns move to one that they do not:", ok)
    print("  which pairs could do it and keep the charge:", [k + 1 for k in range(N) if not com(a[k] + b[k], Q3).any()])

    random.seed(1); good = True
    for _ in range(200):
        M = np.array([[random.randint(-5, 5) for _ in range(3)] for _ in range(3)])
        c = [sum(M[i, j] * a[j] for j in range(3)) for i in range(3)]
        det = (M[0, 0] * (M[1, 1] * M[2, 2] - M[1, 2] * M[2, 1]) - M[0, 1] * (M[1, 0] * M[2, 2] - M[1, 2] * M[2, 0]) + M[0, 2] * (M[1, 0] * M[2, 1] - M[1, 1] * M[2, 0]))
        good &= (c[0] @ c[1] @ c[2] == det * a[0] @ a[1] @ a[2]).all()
    print("\na1 a2 a3 turns by the joint J of the turn, 200 tries:", good)

    nature = collections.Counter({0: 2, -3: 1, 3: 1, 2: 3, -1: 3, -2: 3, 1: 3})      # thirds of charge, one side of a family
    hits = collections.Counter()
    for qs in itertools.combinations_with_replacement(range(-3, 4), N):
        if sum(qs) % 2: continue
        off = -sum(qs) // 2                                                          # opposite states, opposite charge
        for par in (0, 1):
            got = collections.Counter(off + sum(x for x, f in zip(qs, bits(s)) if f) for s in range(DIM) if sum(bits(s)) % 2 == par)
            if got == nature: hits[qs] += 1
    total = sum(1 for qs in itertools.combinations_with_replacement(range(-3, 4), N) if sum(qs) % 2 == 0)
    sizes = collections.Counter(tuple(sorted(map(abs, h))) for h in hits)
    print(f"\nPort charges in thirds from -1 to 1: {total} choices, {len(hits)} give nature's 16 charges on one side.")
    print("  Their sizes, in thirds:", dict(sizes), " (a port can be read filled or empty, which flips its sign)")

    mix = [a[i] @ b[j] for i in range(3) for j in (3, 4)]
    print("\nTurns that mix a quark's pairs with the weak ones: there are", 2 * len(mix), "of them. Does the mass pair rule any out?",
          sum(com(mass, m).any() for m in mix), "of", len(mix), "do not commute with it")
    s0 = 0b01000; print("  an example: a1 b4 takes an electron", bits(s0), "to", bits(int(np.nonzero((a[0] @ b[3])[:, s0])[0][0])), "= antidown")

if __name__ == "__main__": main()
