"""Why would the mark that light puts on a port be the mirror?

The filter's step puts a mirror on a port with the port's names turned, so a mirror whose axis is turned by some angle a. a = 0 is the mirror itself, a = 45 degrees the crossed mirror. Graph and loop as in Passing.py, no turn in any link.
Part 1: how well two routes interfere, for a in steps, before and after the joins close, with a formula.
Part 2: the same formula for long routes, and which light still interferes if it starts with every a alike.
Part 3: light with the crossed mirror in a finished graph: the signs of its loops, a decay, and light that meets every port of every node.
Run:  python -B tools/join-grid/OnlyMirror.py       (a few seconds)
"""
import numpy as np
from JoinGrid import W
from Crossing import nodes, on, ways, PORT, EDGES, E, BELL
from Passing import walk
Z, X = W[2], W[1]
K = lambda a: np.cos(2*a)*Z+np.sin(2*a)*X
D = np.array(np.unravel_index(np.arange(4**E), (4,)*E))

def after(k, links, p):
    """The sign that is left on pairs that have closed, for every pattern of ways: its average, and its average size."""
    one = (np.einsum('ab,cd,kbd->kac', k, k, BELL)*BELL).sum((1,2)); s = np.prod([one[D[e]] for e in links], axis=0)
    return (p*s).sum(), (p*abs(s)).sum(), s

if __name__ == '__main__':
    v = nodes(); p = ways(v).ravel()**2; ports = [ax for ax, _ in walk()]; links = sorted({x//2 for x in ports})
    print("PART 1. A loop of three nodes. 1: the routes interfere fully, 0: not at all")
    print("  a (degrees)  before   after, ways not known   after, ways known   cos^6 2a   ((1+|cos 4a|)/2)^3")
    for d in (0, 5, 10, 15, 22.5, 30, 35, 40, 45):
        a = np.radians(d); u = v
        for ax in ports: u = on(u, K(a), ax)
        b = (u*v).sum(); m, s, _ = after(K(a), links, p); f, g = np.cos(2*a)**6, ((1+abs(np.cos(4*a)))/2)**3
        assert np.allclose([b, m, s], [f, f, g]); print(f"  {d:11.1f}  {b:.3f}    {m:.3f}                   {s:.3f}               {f:.3f}     {g:.3f}")
    print("\nPART 2. Routes round n nodes, by the formula cos^(2n) 2a. Light with every a alike at the start")
    a = np.linspace(-np.pi/4, np.pi/4, 200001)
    for n in (3, 10, 100, 1000, 10000):
        w = np.cos(2*a)**(2*n); print(f"  n = {n:5d}: half strength at {np.degrees(np.arccos(.5**(1/(2*n))))/2:6.2f} degrees from the mirror, and {w.mean():.4f} of the interference is left in all")
    print("\nPART 3. The crossed mirror, after the joins have closed, no turn in any link")
    _, _, s = after(X, links, p); q = p[s < 0].sum(); print(f"  a loop gives +1 in {1-q:.3f} of cases and -1 in {q:.3f}; the mirror gives +1 in {p[after(Z, links, p)[2] > 0].sum():.3f}")
    T = np.array((0, 100, 200, 400, 800)); f = lambda s: (1-(.05+s*.04)**2)**T; row = lambda x: "  ".join(f"{y:.3f}" for y in x)
    print("  share of atoms left after 0, 100, 200, 400, 800 ticks, pulls 0.05 and 0.04, by mirror light ", row(f(1))); print("                                                                        by crossed-mirror light", row((1-q)*f(1)+q*f(-1)))
    u = v
    for ax in range(2*E): u = on(u, X, ax)
    _, _, s = after(X, range(E), p); print(f"  light that meets all three ports of every node: before {(u*v).sum():+.3f}, after +1 in {p[s > 0].sum():.3f} of cases")
