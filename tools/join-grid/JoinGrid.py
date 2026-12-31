"""Graphs of x nodes whose ports are all joined. Every join closes in one of four ways:
0 same, 1 crossed mirror, 2 mirror, 3 opposite (LeftBehind.lean). Which patterns occur, and how often?

A x node reads its three ports as y*z=v up to names, so in its own names all three hold one two-valued index s.
The number for a whole pattern of ways is a sum over s of the product of the links, and its share of the squares is its odds.

Part 1: small graphs, every pattern, nothing assumed but that rule.
Part 2: the rule found there, on a large grid and under other ways to choose who joins.
Part 3: small graphs with a turn in every link.
Run:  python tools/join-grid/JoinGrid.py [picture.png]        (about 20 seconds)
"""
import sys, itertools, collections
import numpy as np
W = np.array([[[1,0],[0,1]], [[0,1],[1,0]], [[1,0],[0,-1]], [[0,1],[-1,0]]], float)
CROSSED, MIRROR = np.array([0,1,0,1]), np.array([0,0,1,1])

def odds(n, edges, theta=0.0):
    """Odds of every pattern of ways. Axis e of the result is the way in which edge e closed."""
    R = np.array([[np.cos(theta),-np.sin(theta)],[np.sin(theta),np.cos(theta)]])
    link = np.einsum('kab,cb->kac', W, R)                      # the way, read against what lies in the link
    states = np.array(list(itertools.product((0,1), repeat=n)))
    amp = np.ones((1, len(states)))
    for a, b in edges:
        amp = (amp[:, None, :] * link[None][:, :, states[:,a], states[:,b]]).reshape(-1, len(states))
    p = amp.sum(1)**2
    assert abs(p.sum() / (2.0**len(edges) * 2.0**n) - 1) < 1e-9, "the four ways must lose nothing"
    return p / p.sum()

def digits(E): return np.array(np.unravel_index(np.arange(4**E), (4,)*E)).T

def is_cut(n, edges, bits):
    """Can the nodes be put in two groups so that exactly the marked links run between the groups?"""
    side = {0: 0}; todo = [0]
    near = collections.defaultdict(list)
    for (a, b), c in zip(edges, bits): near[a].append((b, c)); near[b].append((a, c))
    while todo:
        a = todo.pop()
        for b, c in near[a]:
            if b not in side: side[b] = side[a] ^ c; todo.append(b)
            elif side[b] != side[a] ^ c: return False
    return True

SMALL = {
    'all four joined':      (4, [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]),
    'three to three':       (6, [(a,b) for a in (0,1,2) for b in (3,4,5)]),
    'prism':                (6, [(0,1),(1,2),(2,0),(3,4),(4,5),(5,3),(0,3),(1,4),(2,5)]),
    'chain of double links':(4, [(0,1),(0,1),(1,2),(2,3),(2,3),(3,0)]),
}

def part1():
    print("PART 1. Every pattern on small graphs, no turn")
    for name, (n, edges) in SMALL.items():
        p, D = odds(n, edges), digits(len(edges))
        occurs = p > 1e-12
        rule = np.array([is_cut(n, edges, CROSSED[d]) and MIRROR[d].sum() % 2 == 0 for d in D])
        E = len(edges)
        print(f"  {name:22s} {n} nodes {E} joins: {occurs.sum():6d} of {4**E:6d} patterns occur, "
              f"rule matches: {np.array_equal(occurs, rule)}, all equally often: {np.ptp(p[occurs]) < 1e-12}, 2^(n-1+E-1) = {2**(n+E-2)}")

def honeycomb(L):
    """Hexagon tiling on a doughnut. Node (i,j,0) touches (i,j,1), (i-1,j,1), (i,j-1,1)."""
    idx = lambda i, j, s: 2*((i % L)*L + j % L) + s
    E = [(idx(i,j,0), idx(*b)) for i in range(L) for j in range(L) for b in ((i,j,1),(i-1,j,1),(i,j-1,1))]
    faces = [[3*((i%L)*L+j%L)+k for i, j, k in ((i,j,0),(i,j,2),(i+1,j-1,1),(i+1,j-1,0),(i+1,j,2),(i+1,j,1))] for i in range(L) for j in range(L)]
    return 2*L*L, np.array(E), np.array(faces)

def sample(n, edges, rng):
    """By the rule of part 1: a random two-colouring gives the crossed ones, coins with an even total the mirrors."""
    side = rng.integers(0, 2, n)
    crossed = side[edges[:,0]] ^ side[edges[:,1]]
    mirror = rng.integers(0, 2, len(edges)); mirror[-1] ^= mirror.sum() % 2
    return side, crossed, mirror

def near_corr(edges, x):
    """How much alike neighbouring joins are: 0 is no more than chance."""
    at = collections.defaultdict(list)
    for e, (a, b) in enumerate(edges): at[a].append(e); at[b].append(e)
    pairs = np.array([q for v in at.values() for q in itertools.combinations(v, 2) if q[0] != q[1]])
    y = x - x.mean()
    return (y[pairs[:,0]] * y[pairs[:,1]]).mean() / y.var()

def random_partners(n, rng):
    ports = np.repeat(np.arange(n), 3)
    while True:
        rng.shuffle(ports); e = ports.reshape(-1, 2)
        if (e[:,0] != e[:,1]).all(): return e.copy()
        bad = np.flatnonzero(e[:,0] == e[:,1])
        for k in bad:
            j = rng.integers(len(e)); e[k,1], e[j,1] = e[j,1], e[k,1]
        ports = e.reshape(-1)
        if (e[:,0] != e[:,1]).all(): return e.copy()

def grown(n, rng):
    """Each new node joins the open port that has waited longest or a random one; ports left over join at random."""
    open_, edges = [0,0,0], []
    for v in range(1, n):
        k = 0 if rng.random() < .5 else rng.integers(len(open_))
        edges.append((open_.pop(k), v)); open_ += [v, v]
    rng.shuffle(open_); edges += [(open_[i], open_[i+1]) for i in range(0, len(open_)-1, 2)]
    return np.array([e for e in edges if e[0] != e[1]])

def part2(png):
    print("\nPART 2. The same rule on many nodes")
    rng = np.random.default_rng(7)
    L = 60; n, E, F = honeycomb(L)
    side, crossed, mirror = sample(n, E, rng)
    scatter = rng.integers(0, 2, len(E))
    print(f"  hexagon grid, {n} nodes, {len(E)} joins")
    print(f"    hexagons round which the crossed ones do not cancel: {int((crossed[F].sum(1)%2).sum())} of {len(F)}   (thrown at random: {int((scatter[F].sum(1)%2).sum())})")
    print(f"    hexagons round which the mirrors do not cancel:      {int((mirror[F].sum(1)%2).sum())} of {len(F)}")
    print(f"    each way: {np.round(np.bincount(crossed+2*mirror, minlength=4)/len(E), 3)}")
    for name, e in (("hexagon grid", E), ("partners at random", random_partners(n, rng)), ("grown node by node", grown(n, rng))):
        c, m = [], []
        for _ in range(12):
            _, cr, mi = sample(n, e, rng); c.append(near_corr(e, cr)); m.append(near_corr(e, mi))
        print(f"    {name:20s} neighbours alike: crossed {np.mean(c):+.3f}  mirrors {np.mean(m):+.3f}  (chance: 0 +- {np.std(m)/12**.5:.3f})")
    if png: picture(png, rng)

def part3():
    print("\nPART 3. A turn in every link, every pattern on small graphs")
    for name in ('all four joined', 'three to three'):
        n, edges = SMALL[name]; E = len(edges); D = digits(E); c, m = CROSSED[D], MIRROR[D]
        cut = np.array([is_cut(n, edges, x) for x in c])
        at = [[e for e, ab in enumerate(edges) if v in ab] for v in range(n)]
        pairs = [q for v in at for q in itertools.combinations(v, 2)]
        for th in (0, .1, .2, .4, np.pi/4):
            p = odds(n, edges, th)
            def corr(x):
                mu = p @ x; y = x - mu; var = p @ (y*y)
                return np.mean([p @ (y[:,a]*y[:,b]) / np.sqrt(var[a]*var[b]) if var[a]*var[b] > 1e-15 else 0 for a, b in pairs])
            ways = [p @ (D == k).mean(1) for k in range(4)]
            print(f"  {name:16s} turn {th:.2f}: crossed ones do not cancel {1-p@cut:.3f}, mirrors odd {p@(m.sum(1)%2):.3f}, neighbours alike: crossed {corr(c):+.3f} mirrors {corr(m):+.3f}, ways {np.round(ways,3)}")

def picture(png, rng):
    import matplotlib; matplotlib.use('Agg'); import matplotlib.pyplot as plt
    from matplotlib.collections import LineCollection, PolyCollection
    L = 24; n, E, F = honeycomb(L); side, crossed, mirror = sample(n, E, rng); scatter = rng.integers(0, 2, len(E))
    h = 3**.5/2
    # so that (i,j,1) lies above (i,j,0), and (i-1,j,1) and (i,j-1,1) are its two lower neighbours
    place = lambda i, j: i*np.array([h, 1.5]) + j*np.array([-h, 1.5])
    arms = np.array([[0, 1.], [-h, -.5], [h, -.5]])
    centre = place(L/2, L/2); half = np.array([9.5, 7.5]); inside = lambda q, m=0: (np.abs(q-centre) < half-m).all()
    fig, ax = plt.subplots(1, 2, figsize=(13, 5.9), facecolor='white')
    for A, cr, title, fill in ((ax[0], scatter, "Thrown at random: lines end anywhere", False), (ax[1], crossed, "Left by joins: every line closes", True)):
        thin, walls, dots, cells = [], [], [], []
        for i in range(L):
            for j in range(L):
                p = place(i, j)
                for k in range(3):
                    e = 3*(i*L+j)+k; mid = p + arms[k]/2; nrm = np.array([-arms[k][1], arms[k][0]])*h
                    thin.append((p, p+arms[k]))
                    if cr[e]: walls.append((mid-nrm, mid+nrm))
                    if mirror[e]: dots.append(mid)
                if fill:
                    for c, sg, v in ((p, -1, 2*(i*L+j)), (p+arms[0], 1, 2*(i*L+j)+1)):
                        if side[v]: cells.append([c + sg*a for a in arms])
        ends = collections.Counter(tuple(np.round(q, 3)) for w in walls for q in w if inside(q, .1))
        print(f"    drawn, {title.split(':')[0].lower()}: places where an odd number of lines meet: {sum(v % 2 for v in ends.values())}")
        if fill: A.add_collection(PolyCollection(cells, facecolors='#e3ebff', edgecolors='#e3ebff', linewidths=.3))
        A.add_collection(LineCollection(thin, colors='#d0d4db', linewidths=.8)); A.add_collection(LineCollection(walls, colors='#1f4fd8', linewidths=2.2, capstyle='round'))
        d = np.array(dots); A.plot(d[:,0], d[:,1], 'o', color='#e07b00', ms=3)
        A.set_xlim(centre[0]-half[0], centre[0]+half[0]); A.set_ylim(centre[1]-half[1], centre[1]+half[1]); A.set_aspect('equal'); A.axis('off'); A.set_title(title, fontsize=13)
    fig.tight_layout(rect=(0, .05, 1, 1))
    fig.text(.5, .02, "blue: joins that closed crossed, drawn across the link      orange: joins that closed as a mirror      grey: links between \u00d7 nodes", ha='center', fontsize=11, color='#444')
    fig.savefig(png, dpi=110); print("  picture:", png)

if __name__ == '__main__':
    part1(); part2(sys.argv[1] if len(sys.argv) > 1 else None); part3()
