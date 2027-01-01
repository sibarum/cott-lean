"""How many pairs of ports does a quark need that moves in D directions?   python rebuild.py

n pairs a, b (a a = b b = 0, a b + b a = 1, different pairs independent) hold 4^n products of 1, a + b, a - b and
a b - b a. Any two of these products either have the same order both ways or the opposite sign, so "at right angles"
(u v + v u = 0) is yes or no. Everything is exact, and all choices are tried.

A quark needs D directions of motion and M places for the mass, all at right angles to each other, and a product G that
tells left from right: motion keeps it (G u = u G) and the mass flips it (G m = - m G). M = 2 lets the mass turn.
"""
import itertools

def against(s, t):                                  # do the two products have opposite sign when swapped?
    return bin((s[0] & t[1])).count("1") + bin((s[1] & t[0])).count("1") & 1

def study(n):
    every = [(x, z) for x in range(2 ** n) for z in range(2 ** n)]; some = [s for s in every if s != (0, 0)]
    sets, level, sizes = {0: [()]}, [()], []
    while level:
        nxt = []
        for c in level:
            start = some.index(c[-1]) + 1 if c else 0
            nxt += [c + (s,) for s in some[start:] if all(against(s, t) for t in c)]
        if nxt: sizes.append(len(nxt)); sets[len(nxt[0])] = nxt
        level = nxt
    return every, sets

def halves(every, sets, D, M):
    """Is there room, and does some G tell left from right?"""
    k = D + M
    if k not in sets: return None
    good = 0; tried = 0
    for c in sets[k]:
        for mass in itertools.combinations(c, M):
            move = [u for u in c if u not in mass]; tried += 1
            good += any(all(not against(g, u) for u in move) and all(against(g, m) for m in mass) for g in every)
    return tried, good

if __name__ == "__main__":
    data = {n: study(n) for n in (1, 2, 3)}
    for n, (_, sets) in data.items(): print(f"{n} pair{'s' * (n > 1)}: {2 ** n} parts, at most {max(sets)} directions at right angles")
    for M, text in ((2, "a mass that can turn (two places)"), (1, "a mass that cannot turn (one place)")):
        print(f"\nWith {text}:")
        for D in (1, 2, 3, 4, 5):
            row = []
            for n, (every, sets) in data.items():
                r = halves(every, sets, D, M)
                row.append("no room" if r is None else "room, left and right" if r[0] == r[1] else "room, no left and right" if r[1] == 0 else f"left and right in {r[1]} of {r[0]}")
            print(f"  {D} direction{'s' * (D > 1)} of motion:   " + "   |   ".join(f"{n} pair{'s' * (n > 1)}: {t}" for n, t in zip(data, row)))
