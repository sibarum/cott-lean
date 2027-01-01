"""Where is the record when light passes the ports of a joined graph?

Light meets a port by one x (Crossing.py). That x has three ports: the light in, the light out, and the port it meets. So the port itself is the record: on one route of the light a mark is put on it.
Graph, turn and loop as in Crossing.py. The light meets every port on its way once.
Part 1: how well its two routes interfere as it goes along, port by port.       Part 2: other kinds of mark than the mirror.       Part 3: an extra record at every port.
Run:  python -B tools/join-grid/Passing.py       (about 10 seconds)
"""
import numpy as np
from JoinGrid import W
from LoneEighth import R
from Crossing import nodes, on, ways, PORT, EDGES, E, BELL
I, Z, X = np.eye(2), W[2], W[1]

def walk():
    """Round nodes 0, 1, 2: the ports in the order in which light meets them, from a port of node 0 back to node 0."""
    e = {frozenset(x): k for k, x in enumerate(EDGES)}; out = []
    for a, b in ((0,1), (1,2), (2,0)):
        k = e[frozenset((a, b))]; i = EDGES[k].index(a); out += [(PORT[k, i], f"leaves node {a}"), (PORT[k, 1-i], f"enters node {b}")]
    return out

def part1():
    print("PART 1. Mirror marks, no turn in any link. 1: no record of the route, 0: a full record")
    v = nodes(); w = ways(v); u = v
    for ax, name in walk():
        u = on(u, Z, ax); before = (v*u).sum()
        x = ways(u); print(f"  {name}: before the joins close {abs(before):.3f}, after {np.abs(w*x).sum():.3f}")
    print("  (after: for a given set of ways, averaged over the sets)")

def part2():
    print("\nPART 2. Other marks, all ports of the loop. 'known': the ways are known, so a sign that is fixed by them does no harm")
    ps = [ax for ax, _ in walk()]; e0 = ps[0]//2
    K = lambda f: np.cos(f)*Z+np.sin(f)*X
    for name, k in [("mirror", Z), ("crossed mirror", X), ("opposite", W[3])] + [(f"between, {d} degrees from the mirror", K(2*np.radians(d))) for d in (5, 10, 22.5)]:
        r = []
        for t in (0, np.pi/4):
            v = on(nodes(), R(t), 2*e0); u = v
            for ax in ps: u = on(u, k, ax)
            a, b = ways(v), ways(u)
            # after the joins: the same marks on pairs that have closed
            ex = 1.
            g = np.einsum('ab,cd,kbd->kac', k, k, BELL); one = (g*BELL).sum((1,2)); D = np.array(np.unravel_index(np.arange(4**E), (4,)*E))
            for e in {p//2 for p in ps}: ex = ex*one[D[e]]
            p = a.ravel()**2; r.append(((a*b).sum(), (p*ex).sum(), (p*abs(ex)).sum()))
        print(f"  {name:36s} no turn: before {r[0][0]:+.3f}, after {r[0][1]:+.3f}, after with ways known {r[0][2]:.3f};   an eighth on the loop: {r[1][0]:+.3f}, {r[1][1]:+.3f}, {r[1][2]:.3f}")

def part3():
    print("\nPART 3. One joined pair, and a fresh record at each of its two ports that also takes down the route")
    v = np.einsum('ab,c,d->abcd', BELL[0], [1,0], [1,0])
    m = on(on(v, Z, 0), Z, 1); f = on(on(m, X, 2), X, 3); g = on(on(f, X, 2), X, 3)
    print(f"  ports only {(v*m).sum():+.0f}, with the extra records {(v*f).sum():+.0f}, if each extra record is met a second time {(v*g).sum():+.0f}")

if __name__ == '__main__': part1(); part2(); part3()
