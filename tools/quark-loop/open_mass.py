"""The mass of a quark as open ports: which turns of the left half alone do they allow, and how can quarks share them?

  A u = x v,   B v = y u      u left, v right, x and y the two ports of the mass

Only turns are followed. A node a x b = c adds them, a node a + b = c makes them equal. Everything is exact.
"""
import itertools, collections
from fractions import Fraction as F


def reduce_rows(rows):
    """Integer row echelon form."""
    rows = [list(r) for r in rows if any(r)]; out = []; n = len(rows[0]) if rows else 0
    for c in range(n):
        while True:
            live = [r for r in rows if r[c]]
            if len(live) < 2: break
            p = min(live, key=lambda r: abs(r[c]))
            for r in rows:
                if r is not p and r[c]:
                    k = r[c] // p[c]
                    for i in range(n): r[i] -= k * p[i]
        if live:
            out.append((c, live[0])); rows = [r for r in rows if r is not live[0]]
    return out


def inside(v, ech):
    v = list(v)
    for c, r in ech:
        if v[c] % r[c]: return False
        k = v[c] // r[c]; v = [a - k * b for a, b in zip(v, r)]
    return not any(v)


def steps(rows, v):
    """The turns left to v: 1 means none, q means multiples of 1/q, 0 means any."""
    ech = reduce_rows(rows)
    for q in range(1, 65):
        if inside([q * a for a in v], ech): return q
    return 0


def node_rows(kind, a, b, c, n):
    """Names: 0 = x, 1 = y, 2 = a plain number (never turns), 3.. = new."""
    def e(*pairs):
        r = [0] * n
        for v, s in pairs:
            if v != 2: r[v - (v > 2)] += s
        return r
    return [e((a, 1), (b, 1), (c, -1))] if kind else [e((a, 1), (c, -1)), e((b, 1), (c, -1))]


def one_quark():
    print("One quark. The left half turns alone by s: x turns by s and y by -s.")
    print("  x and y one port:      ", end="")
    print({0: "any turn", 1: "no turn"}.get(s := steps([[2]], [1]), f"multiples of 1/{s}"))
    print("  x and y separate ports:", "any turn" if steps([[1, 1]], [1, 0]) == 0 else "?")
    for k in (1, 2):
        names = 3 + k; seen = {}
        nodes = [(t, a, b, c) for t in (0, 1) for a in range(names) for b in range(a, names) for c in range(names)
                 if not (t == 0 and c in (a, b))]
        for g in itertools.combinations(nodes, k):
            new = collections.Counter(v for nd in g for v in nd[1:] if v > 2)
            if any(c < 2 for c in new.values()) or not any(v < 2 for nd in g for v in nd[1:]): continue
            if any(v == 4 for v in new) and 3 not in new: continue
            n = names - 1
            rows = [[1, 1] + [0] * (n - 2)] + [r for nd in g for r in node_rows(*nd, n)]
            seen[g] = steps(rows, [1] + [0] * (n - 1))
        c = collections.Counter(seen.values())
        print(f"  {k} node{'s' if k > 1 else ''} on the ports, {len(seen)} ways:",
              ", ".join(f"{m} allow {'any turn' if q == 0 else 'none' if q == 1 else f'1/{q}'}" for q, m in sorted(c.items())))
        nm = lambda v: ("x", "y", "number", "n", "o")[v]
        for q in sorted(c):
            if k == 1 and q != 1:
                for g, s in seen.items():
                    if s == q:
                        t, a, b, d = g[0]; print(f"      {'any' if q == 0 else f'1/{q}'}: {nm(a)} {'x' if t else '+'} {nm(b)} = {nm(d)}")


def sharings(items):
    """All ways to put the items into groups."""
    if not items: yield []; return
    head, rest = items[0], items[1:]
    for p in sharings(rest):
        yield [[head]] + p
        for i in range(len(p)): yield p[:i] + [[head] + p[i]] + p[i + 1:]


# left and right halves, in units of the electron's charge, before the mass is held (known physics, typed in)
NATURE = {"up": (F(1, 6), F(2, 3)), "down": (F(1, 6), F(-1, 3)), "neutrino": (F(-1, 2), F(0)), "electron": (F(-1, 2), F(-1))}


def shared(kinds):
    ports = [(k, s) for k in kinds for s in (1, -1)]                       # x turns by left - right, y against it
    turn = {(k, s): s * (NATURE[k][0] - NATURE[k][1]) for k, s in ports}
    name = lambda p: ("x_" if p[1] == 1 else "y_") + p[0]
    total = fits = 0; best = None
    for p in sharings(ports):
        total += 1
        if all(len({turn[q] for q in g}) == 1 for g in p):
            fits += 1
            if best is None or len(p) < len(best): best = p
    print(f"  {', '.join(kinds)}: {total} ways to share, {fits} fit nature's numbers; the one with the fewest ports has {len(best)}:")
    for g in sorted(best, key=lambda g: -turn[g[0]]): print(f"      turns by {str(turn[g[0]]):>4}: {' = '.join(map(name, sorted(g)))}")


def gaps():
    print("\nUp and down with their left halves alike, and one pair (x, y) for both masses. Names: left, up right, down right, x")
    for label, down in (("same way round", 1), ("crossed", -1)):
        rows = [[1, -1, 0, -1], [1, 0, -1, -down]]
        print(f"  {label:15}: is (up right - down right) = 0 forced? {steps(rows, [0, 1, -1, 0]) == 1};",
              f"is it -2 x? {steps(rows, [0, 1, -1, 2]) == 1};  is the left's own turn fixed? {steps(rows, [1, 0, 0, 0]) != 0}")


def charges():
    print("\nCharges when up - down = 1, and three quarks at a joint add to a whole number. down = d/36, from -1 to 0:")
    for k in range(-36, 1):
        d = F(k, 36); u = d + 1
        if all((i * u + (3 - i) * d).denominator == 1 for i in range(4)):
            print(f"  up {str(u):>4}, down {str(d):>4}    three ups {3 * u}, two ups and a down {2 * u + d}, one up and two downs {u + 2 * d}, three downs {3 * d}")


if __name__ == "__main__":
    one_quark()
    print("\nSharing the ports of the mass between kinds, with nature's numbers typed in:")
    shared(["up", "down"]); shared(["up", "down", "electron"]); shared(["up", "down", "neutrino", "electron"])
    gaps(); charges()
