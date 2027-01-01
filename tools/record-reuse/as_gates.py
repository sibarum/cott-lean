"""Rewrite circuits of meetings and turns as lists of gates: python as_gates.py < circuits.jsonl"""
import json
import sys

for line in sys.stdin:
    c = json.loads(line)
    word, signal, spins = c["meetings"], iter(c["signal"]), iter(c["spins"])
    gates, last = [], len(word) - 1 - word[::-1].index(0)
    for k, m in enumerate(word):
        if k == last:
            start = len(gates)
        gates.append(["cx", 0, m + 1])
        if m in word[k + 1:]:
            gates.append(["turn", m + 1, *next(spins)])
        if k < len(word) - 1:
            gates.append(["turn", 0, *next(signal)])
    print(json.dumps({"gates": gates, "record": 1, "from": start}))
