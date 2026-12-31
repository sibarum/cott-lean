"""The drawing in the note: one patch of the hexagon grid without turns, and the same patch with a turn in every link.
Run:  python tools/join-grid/Figure.py        (prints an SVG)
"""
import collections
import numpy as np
from JoinGrid import honeycomb
from Ends import Grid, p_of

def figure(turn=.15, seed=5):
    rng = np.random.default_rng(seed); g = Grid(20); L = g.L; h = 3**.5/2
    side = rng.integers(0, 2, 2*L*L); before = side[g.E[:,0]] ^ side[g.E[:,1]]
    after = before.copy(); np.bitwise_xor.at(after, g.flips(p_of(turn), rng), 1)
    place = lambda i, j: i*np.array([h, 1.5]) + j*np.array([-h, 1.5])
    arms = np.array([[0, 1.], [-h, -.5], [h, -.5]]); half = np.array([5.6, 4.6]); c0 = place(L/2, L/2); u = 21
    out = ['<svg viewBox="0 0 500 226" role="img" aria-label="Two copies of one patch of a hexagon grid with blue lines across its links. On the left every line closes. On the right some lines stop inside it, and each stop is marked with a dot.">']
    counts = []
    for k, bits in enumerate((before, after)):
        X = lambda q: (q-c0+half)*u*[1, -1] + [0, 2*half[1]*u]          # inside its own frame, which cuts off what runs out of it
        links, walls, meet = [], [], collections.Counter()
        for i in range(L):
            for j in range(L):
                p = place(i, j)
                for a in range(3):
                    mid = p + arms[a]/2; n = np.array([-arms[a][1], arms[a][0]])*h; w = (mid-n, mid+n)
                    if (np.abs(np.array([p, p+arms[a]])-c0) < half+1).all(): links.append((X(p), X(p+arms[a])))
                    if bits[3*(i*L+j)+a]:
                        for q in w: meet[tuple(np.round(q, 3))] += 1
                        if (np.abs(np.array(w)-c0) < half+2).all(): walls.append((X(w[0]), X(w[1])))
        path = lambda ls: ''.join(f'M{a[0]:.0f} {a[1]:.0f}L{b[0]:.0f} {b[1]:.0f}' for a, b in ls)
        ends = [X(np.array(q)) for q, m in meet.items() if m % 2 and (np.abs(np.array(q)-c0) < half-.25).all()]
        counts.append(len(ends)); wide, high = 2*half*u
        out.append(f'<svg x="{k*(wide+28)+2:.0f}" y="4" width="{wide:.0f}" height="{high:.0f}" viewBox="0 0 {wide:.0f} {high:.0f}">')
        out.append(f'<path d="{path(links)}" fill="none" stroke="currentColor" stroke-width="1" opacity=".18"/><path d="{path(walls)}" fill="none" stroke="#00f" stroke-width="2.2" stroke-linecap="round"/>')
        out += [f'<circle cx="{e[0]:.0f}" cy="{e[1]:.0f}" r="5" fill="#e07b00"/>' for e in ends] + ['</svg>']
        out.append(f'<text x="{k*(2*half[0]*u+28)+half[0]*u:.0f}" y="220" text-anchor="middle" font-size="13" fill="currentColor">{("no turn: every line closes", "a small turn: lines can end")[k]}</text>')
    return ''.join(out) + '</svg>', counts

if __name__ == '__main__': print(figure()[0])
