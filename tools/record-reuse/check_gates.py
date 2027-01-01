"""Check the answers for circuits with a list of gates against a full calculation.

    python check_gates.py <program> [seed]

Random circuits with a signal and up to 5 records, CX, CZ and SWAP between any wires, and any place to change to a fresh record. Both circuits are
run on every value of all wires, in exact numbers a + b w + c w^2 + d w^3 with w^4 = -1. The two are the same for every test exactly when the sixteen
sums over the final records of conj(K[s][a]) K[t][b] agree. It shares no code and no method with the program. Standard Python only.
"""
import json
import math
import random
import subprocess
import sys
from collections import Counter
from pathlib import Path

ZERO, ONE, I = (0, 0, 0, 0), (1, 0, 0, 0), (0, 0, 1, 0)


def add(u, v):
    return tuple(a + b for a, b in zip(u, v))


def mul(u, v):
    out = [0] * 4
    for i, a in enumerate(u):
        for j, b in enumerate(v):
            out[(i + j) % 4] += a * b if i + j < 4 else -a * b
    return tuple(out)


def conj(u):
    return (u[0], -u[3], -u[2], -u[1])


def neg(u):
    return tuple(-a for a in u)


W3 = (0, 0, 0, 1)
# matrices [[00, 01], [10, 11]], not divided by sizes
LOCAL = {
    "id": (ONE, ZERO, ZERO, ONE), "h": (ONE, ONE, ONE, neg(ONE)), "x": (ZERO, ONE, ONE, ZERO), "y": (ZERO, neg(I), I, ZERO), "z": (ONE, ZERO, ZERO, neg(ONE)),
    "s": (ONE, ZERO, ZERO, I), "sdg": (ONE, ZERO, ZERO, neg(I)), "t": (ONE, ZERO, ZERO, (0, 1, 0, 0)), "tdg": (ONE, ZERO, ZERO, neg(W3)),
}
TURNS = [(1, 1), (3, 4), (2, 3), (1, -1), (0, 1)]


def circuit(rng):
    n = rng.randint(1, 5)
    names = rng.choice([["h", "s", "t"], ["h", "t", "tdg"], list(LOCAL), ["h", "s", "x", "z"], ["turn", "h"], ["turn", "t", *LOCAL]])
    signal_controls = rng.random() < 0.5
    gates = []
    for _ in range(rng.randint(3, 16)):
        if rng.random() < 0.5:
            if signal_controls:
                gates.append(["cx", 0, rng.randint(1, n)])
            else:
                gates.append([rng.choice(["cx", "cx", "cz", "swap"]), *rng.sample(range(n + 1), 2)])
        else:
            name = rng.choice(names)
            wire = rng.choice([0, rng.randint(0, n)])
            gates.append([name, wire, *rng.choice(TURNS)] if name == "turn" else [name, wire])
    used = sorted({w for g in gates if g[0] in ("cx", "cz", "swap") for w in g[1:]} - {0})
    if not used:
        return circuit(rng)
    record = rng.choice(used)
    c = {"gates": gates, "record": record}
    if rng.random() < 0.5:
        c["from"] = rng.randrange(len(gates))
    return c


def sums(case, fresh):
    gates, A = case["gates"], case["record"]
    start = case.get("from", max([k for k, g in enumerate(gates) if g[0] in ("cx", "cz", "swap") and A in g[1:]]))
    new = 1 + max(w for g in gates for w in (g[1:2] if g[0] == "turn" else g[1:]))
    size, K = 1, [{}, {}]
    for a in (0, 1):
        state = {a: ONE}
        for k, g in enumerate(gates):
            wires = [new if fresh and k >= start and w == A else w for w in (g[1:2] if g[0] == "turn" else g[1:])]
            to = {}
            for r, w in state.items():
                b = [r >> i & 1 for i in wires]
                if g[0] == "cx":
                    out = [(r ^ (b[0] << wires[1]), w)]
                elif g[0] == "cz":
                    out = [(r, neg(w) if b[0] and b[1] else w)]
                elif g[0] == "swap":
                    out = [(r ^ ((b[0] ^ b[1]) << wires[0]) ^ ((b[0] ^ b[1]) << wires[1]), w)]
                else:
                    if g[0] == "turn":
                        p, q = [(x, 0, 0, 0) for x in g[2:]]
                        m = (p, q, neg(q), p)
                    else:
                        m = LOCAL[g[0]]
                    i = wires[0]
                    out = [((r & ~(1 << i)) | (v << i), mul(m[2 * v + b[0]], w)) for v in (0, 1)]
                for r2, w2 in out:
                    to[r2] = add(to.get(r2, ZERO), w2)
            state = {r: w for r, w in to.items() if w != ZERO}
            if a == 0:
                size *= 2 if g[0] == "h" else g[2] ** 2 + g[3] ** 2 if g[0] == "turn" else 1
        K[a] = state
    G = {}
    for a in (0, 1):
        for b in (0, 1):
            for r, w in K[a].items():
                for t in (0, 1):
                    u = K[b].get((r & ~1) | t)
                    if u:
                        key = (r & 1, a, t, b)
                        G[key] = add(G.get(key, ZERO), mul(conj(w), u))
    return G, size


VEC = {"0": (ONE, ZERO), "1": (ZERO, ONE), "+": (ONE, ONE), "-": (ONE, neg(ONE)), "+i": (ONE, I), "-i": (ONE, neg(I))}


def chance(G, size, v, w):
    """|sum conj(w[s]) K[s][a] v[a]|^2 over the final records, as exact number and its divisor."""
    total = ZERO
    for (s, a, t, b), g in G.items():
        total = add(total, mul(mul(mul(w[s], conj(v[a])), mul(conj(w[t]), v[b])), g))
    return total, size * sum(x != ZERO for x in v) * sum(x != ZERO for x in w)


def number(u):
    assert u[2] == 0 and u[1] == -u[3]
    return u[0] + u[1] * math.sqrt(2)


def main():
    program, seed = str(Path(sys.argv[1]).resolve()), int(sys.argv[2]) if len(sys.argv) > 2 else 1
    rng = random.Random(seed)
    cases = [circuit(rng) for _ in range(5000)]
    text = "".join(json.dumps(c) + "\n" for c in cases)
    ask = lambda *o: subprocess.run([program, *o], input=text, capture_output=True, text=True, check=True).stdout.split("\n")[:-1]
    plain, told = ask(), [json.loads(x) for x in ask("--explain")]
    assert len(plain) == len(told) == len(cases)
    wrong = gaps = 0
    count = Counter()
    for c, a, t in zip(cases, plain, told):
        (G, n), (H, m) = sums(c, False), sums(c, True)
        assert n == m
        same = all(G.get(k, ZERO) == H.get(k, ZERO) for k in {*G, *H})
        v = "RETIRE" if same else "KEEP"
        count[v] += 1
        if a != v or t["verdict"] != v:
            wrong += 1
            if wrong == 1:
                print("first wrong:", json.dumps(c), a, v)
        elif v == "KEEP":
            i, o = VEC[t["input"]], VEC[t["outcome"]]
            (x, d), (y, _) = chance(G, n, i, o), chance(H, n, i, o)
            true = number(add(x, neg(y))) / d
            told_gap = eval(t["gap"], {"sqrt2": math.sqrt(2)})
            gaps += abs(true - told_gap) > 1e-9 or abs(true - float(t["about"])) > 1e-5 or abs(true) < 1e-9
    print(f"{len(cases)} circuits, {wrong} wrong answers, {gaps} wrong gaps, {dict(count)}")
    return int(wrong + gaps > 0)


if __name__ == "__main__":
    sys.exit(main())
