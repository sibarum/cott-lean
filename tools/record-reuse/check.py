"""Check the program against a full calculation that lists every history of the records.

    python check.py <program> [seed]

Random circuits, up to 7 records, with the other records met once or twice in any order. For each, both circuits are run in whole numbers on every
value of the signal and of all records. Then isolated tests and a test with a reference are compared, and so are the gaps that --explain reports.
It shares no code and no method with the program. Standard Python only.
"""
import json
import random
import subprocess
import sys
from collections import Counter
from fractions import Fraction
from pathlib import Path

MENU = [(1, 0), (0, 1), (1, 1), (1, -1), (3, 4), (4, -3), (2, 3), (-5, 12), (2, 0), (-1, -1)]


def circuit(rng):
    """Record 0 three times, n others once or twice, any order. Turns are often special, so that all three answers occur."""
    n = rng.randint(0, 6)
    word = [0] * 3 + [i for i in range(1, n + 1) for _ in range(rng.choice([1, 2, 2, 2]))]
    rng.shuffle(word)
    special = rng.choice([0.3, 0.6, 0.9])
    turn = lambda: rng.choice(MENU[:4]) if rng.random() < special else rng.choice(MENU)
    spins = sum(m in word[k + 1:] for k, m in enumerate(word))
    return {"meetings": word, "signal": [turn() for _ in word[1:]], "spins": [turn() for _ in range(spins)]}


def maps(case, fresh):
    """The signal map for each final value of the records, as {records: [[k00, k01], [k10, k11]]}. Also the size."""
    word, signal, spins = case["meetings"], iter(case["signal"]), iter(case["spins"])
    last = len(word) - 1 - word[::-1].index(0)
    new = max(word) + 1
    size, out = 1, {}
    steps = []
    for k, m in enumerate(word):
        steps.append(("meet", new if fresh and k == last else m, None))
        if m in word[k + 1:]:
            steps.append(("spin", m, next(spins)))
        if k < len(word) - 1:
            steps.append(("turn", None, next(signal)))
    for _, _, t in steps:
        if t:
            size *= t[0] ** 2 + t[1] ** 2
    for a in (0, 1):
        state = {(a, 0): 1}
        for kind, i, t in steps:
            to = Counter()
            for (s, r), w in state.items():
                if kind == "meet":
                    to[s, r ^ (s << i)] += w
                    continue
                p, q = t
                b = s if kind == "turn" else r >> i & 1
                flip = (1 - s, r) if kind == "turn" else (s, r ^ (1 << i))
                to[s, r] += p * w                       # (x, y) -> (p x + q y, p y - q x)
                to[flip] += (-q if b == 0 else q) * w
            state = {k: w for k, w in to.items() if w}
        for (s, r), w in state.items():
            out.setdefault(r, [[0, 0], [0, 0]])[s][a] = w
    return list(out.values()), size


def odds(ks, v, w):
    return sum(sum(w[s] * v[a] * k[s][a] for s in (0, 1) for a in (0, 1)) ** 2 for k in ks)


VEC = {"0": (1, 0), "1": (0, 1), "+": (1, 1), "-": (1, -1)}


def judge(case):
    one, size = maps(case, False)
    two, same = maps(case, True)
    assert size == same
    # A test of the signal is a quadratic in v times one in w, so these nine fix all.
    nine = [(1, 0), (0, 1), (1, 1)]
    local = any(odds(one, v, w) != odds(two, v, w) for v in nine for w in nine)
    bell = lambda ks: sum((k[0][0] + k[1][1]) ** 2 + (k[0][1] - k[1][0]) ** 2 for k in ks)
    joint = Fraction(bell(one) - bell(two), 4 * size)
    return ("KEEP_LOCAL" if local else "KEEP_JOINT" if joint else "RETIRE"), one, two, size, joint


def main():
    program, seed = str(Path(sys.argv[1]).resolve()), int(sys.argv[2]) if len(sys.argv) > 2 else 1
    rng = random.Random(seed)
    cases = [circuit(rng) for _ in range(6000)]
    text = "".join(json.dumps(c) + "\n" for c in cases)
    ask = lambda *o: subprocess.run([program, *o], input=text, capture_output=True, text=True, check=True).stdout.split("\n")[:-1]
    plain, told = ask(), [json.loads(x) for x in ask("--explain")]
    assert len(plain) == len(told) == len(cases)
    wrong = gaps = 0
    count = Counter()
    for c, a, t in zip(cases, plain, told):
        v, one, two, size, joint = judge(c)
        count[v] += 1
        wrong += a != v or t["verdict"] != v
        if v == "KEEP_JOINT":
            gaps += Fraction(t["gap"]) != joint
        elif v == "KEEP_LOCAL" and t["verdict"] == v:
            i, o = VEC[t["input"]], VEC[t["outcome"]]
            n = size * (i[0] ** 2 + i[1] ** 2) * (o[0] ** 2 + o[1] ** 2)
            true = Fraction(odds(one, i, o) - odds(two, i, o), n)
            gaps += true != Fraction(t["gap"]) or true == 0
    print(f"{len(cases)} circuits, {wrong} wrong answers, {gaps} wrong gaps, {dict(count)}")
    return int(wrong + gaps > 0)


if __name__ == "__main__":
    sys.exit(main())
