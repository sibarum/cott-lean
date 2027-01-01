"""What does light pick up when it crosses a joined link? Here every port is kept, and the light meets ports one at a time with the filter's own step.

Four x nodes, all joined (6 links, 12 ports). One link holds a turn. That link has an inner port, beside its node, and an outer port, past the turn, where the join is made.
The light has a pair of routes. On one of them it meets ports round a loop of three links. Then it is asked whether the two routes still agree.
The light can come before the joins close or after. A join that has closed leaves its two ports in the way in which it closed.
Ports hold real numbers, and odds are squares of numbers, as in ordinary quantum mechanics.
Run:  python -B tools/join-grid/Crossing.py       (a few seconds)
"""
import itertools
import numpy as np
from JoinGrid import W, SMALL, CROSSED
from LoneEighth import R
I, Z, X = np.eye(2), W[2], W[1]
n, EDGES = SMALL['all four joined']; E = len(EDGES)
PORT = {}                                                     # (link, end) -> axis
for e in range(E): PORT[e, 0], PORT[e, 1] = 2*e, 2*e+1

def step_is_mirror():
    """The filter's step is S = (1 + a + m - a m)/2, a on the light and m on what it meets. With the port renamed by x -> (1-x)/(1+x) it puts a mirror on the port for one route and nothing for the other."""
    a, m = np.kron(Z, I), np.kron(I, X); S = (np.eye(4)+a+m-a@m)/2; H = np.array([[1,1],[1,-1]])/2**.5
    return np.allclose(np.kron(I, H) @ S @ np.kron(I, H), np.diag([1,1,1,-1]))

def nodes():
    """Every node holds the same side in all its three ports."""
    v = np.zeros((2,)*(2*E))
    for s in itertools.product((0,1), repeat=n): v[tuple(s[EDGES[e][k]] for e in range(E) for k in (0,1))] = 1
    return v/np.linalg.norm(v)

def on(v, M, axis): return np.moveaxis(np.tensordot(M, v, (1, axis)), 0, axis)

BELL = np.array([w.ravel() for w in W]).reshape(4, 2, 2)/2**.5
def ways(v):
    """The number for every pattern of ways."""
    for e in range(E): v = np.moveaxis(np.tensordot(BELL, v, ((1,2), (e, e+1))), 0, e)
    return v

def meet(v, what, loop, turned, t):
    """The mirrors that one route of the light puts on the ports it meets. Before this the turn is already in the link: the outer port is the live one, and the inner one is that port turned back."""
    inner = R(t) @ Z @ R(-t)
    seq = []
    for e in loop:
        a, b = PORT[e, 0], PORT[e, 1]; i = inner if e == turned else Z
        if what == 'both ports of each join': seq += [(Z, a), (Z, b)]
        if what == 'inner port and far port': seq += [(i, a), (Z, b)]
        if what == 'one port of each join': seq += [(Z, a)]
        if what == 'each port on the way, twice': seq += [(i, a), (i, a), (Z, a), (Z, a), (Z, b), (Z, b)]
        if what == 'link and join': seq += [(i, a), (Z, a), (Z, a), (Z, b)]
    for M, ax in seq: v = on(v, M, ax)
    return v

def run(t, turned, loop, what, early):
    v = on(nodes(), R(t), PORT[turned, 0]); w = ways(v); p = w**2
    if early:
        u = ways(meet(v, what, loop, turned, t)); agree = (w+u)**2/4; differ = (w-u)**2/4
    else:
        ex = np.ones((4,)*E)                                                # what the light finds in a pair that has closed in way k
        for e in range(E):
            r = []
            for k in range(4):
                b = np.zeros((2,)*(2*E)); ix = [0]*(2*E); ix[2*e] = ix[2*e+1] = slice(None); b[tuple(ix)] = BELL[k]
                r.append((b*meet(b, what, [e] if e in loop else [], turned, t)).sum())
            ex = ex*np.array(r).reshape([-1 if f == e else 1 for f in range(E)])
        agree, differ = p*(1+ex)/2, p*(1-ex)/2
    assert abs(agree.sum()+differ.sum()-1) < 1e-9
    D = np.array(np.unravel_index(np.arange(4**E), (4,)*E)).T; tri = [[e for e in range(E) if v0 not in EDGES[e]] for v0 in range(n)]
    mark = np.any([CROSSED[D[:, L]].sum(1) % 2 for L in tri], axis=0).reshape(w.shape)
    sd = lambda m: (agree[m].sum()-differ[m].sum())/max(p[m].sum(), 1e-15)
    return p[mark].sum(), sd(~mark), sd(mark), agree.sum()-differ.sum(), np.allclose(agree+differ, p)

def decay(t, inner, a=.05, b=.04, ticks=(0, 100, 200, 400, 800)):
    """An atom in a finished graph. In each tick light leaves by route a, or by route b past the turned link, whose two ports are in the way in which it closed. The same two ports are there in every tick.
    Share of atoms left, over all ways of that link (mark and no mark)."""
    U = np.kron(R(t) @ Z @ R(-t) if inner else Z, Z); out = np.zeros(len(ticks)); stay = np.eye(4)-(a*np.eye(4)+b*U) @ (a*np.eye(4)+b*U).T
    for k, odds in ((0, np.cos(t)**2), (1, np.sin(t)**2)):                  # no mark: as if it closed as "same"; a mark: crossed
        v = BELL[k].ravel(); rho = odds*np.outer(v, v); w, V = np.linalg.eigh(stay); K = V @ np.diag(np.sqrt(w)) @ V.T; j = 0
        for i in range(max(ticks)+1):
            if i in ticks: out[ticks.index(i)] += np.trace(rho)
            rho = K @ rho @ K
    return out

if __name__ == '__main__':
    print("the light's meeting is one filter step:", step_is_mirror())
    loop = [e for e in range(E) if 3 not in EDGES[e]]; off = next(e for e in range(E) if e not in loop)
    print("sign between the routes, on average: +1 they agree, -1 they cancel, 0 no telling. 'mark': the ways show the turned link")
    for name, t in (("an eighth", np.pi/4), ("0.3", .3)):
        print(f"  turn {name}; cos 2t = {np.cos(2*t):.3f}, its square {np.cos(2*t)**2:.3f}")
        for what in ('both ports of each join', 'inner port and far port', 'link and join', 'each port on the way, twice', 'one port of each join'):
            for early in (True, False):
                m, no, yes, al, quiet = run(t, loop[0], loop, what, early); o = run(t, off, loop, what, early)
                print(f"    {what:28s} {'before' if early else 'after '} the joins: no mark {no:+.3f}, mark {yes:+.3f}, all {al:+.3f};  turned link not on the loop {o[3]:+.3f};  odds of a mark {m:.3f}, ways left as they were: {quiet}")
    print("share of atoms left after 0, 100, 200, 400, 800 ticks, pulls 0.05 and 0.04, light after the joins")
    row = lambda x: "  ".join(f"{v:.3f}" for v in x); T = np.array((0, 100, 200, 400, 800)); f = lambda s: (1-(.05+s*.04)**2)**T
    print("    no turned link on a route        ", row(f(1)))
    for name, t in (("an eighth", np.pi/4), ("0.3", .3)):
        print(f"    turn {name}: meets the join      ", row(decay(t, False)), "  = cancel in a share sin^2 t:", np.allclose(decay(t, False), np.cos(t)**2*f(1)+np.sin(t)**2*f(-1)))
        q = (1-np.cos(2*t)**2)/2
        print(f"    turn {name}: meets the whole link", row(decay(t, True)), f"  = cancel in a share {q:.3f}:", np.allclose(decay(t, True), (1-q)*f(1)+q*f(-1)), "; one middle speed would be", row((1-(.05**2+.04**2))**T))
