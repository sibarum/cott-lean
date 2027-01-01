"""Which turns can move the joint number (the gap of "same or opposite")?

1500 random circuits, calculated in full by check.py. In each, the signal turns outside the stretch between the first two meetings with A are
changed, and the first turn of A. Then, separately, the signal turns inside that stretch. A program and not a proof.
"""
import random
import check

rng = random.Random(5)
outside = inside = 0
for _ in range(1500):
    c = check.circuit(rng)
    word = c["meetings"]
    first, second, _ = [k for k, m in enumerate(word) if m == 0]
    new = lambda: rng.choice(check.MENU)
    gap = check.judge(c)[4]
    spins = list(c["spins"])
    spins[sum(m in word[k + 1:] for k, m in enumerate(word[:first]))] = new()
    signal = [t if first <= k < second else new() for k, t in enumerate(c["signal"])]
    outside += check.judge({"meetings": word, "signal": signal, "spins": spins})[4] != gap
    signal = [new() if first <= k < second else t for k, t in enumerate(c["signal"])]
    inside += check.judge({"meetings": word, "signal": signal, "spins": c["spins"]})[4] != gap
print(f"1500 circuits. Changed by the turns outside: {outside}. By the turns inside: {inside}.")
