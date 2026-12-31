"""A hexagon grid whose links each turn by a quarter, or with odds f by an eighth (the odds TurnOdds.py counts out are near f = 0.09).
"Lines lost" is as in Ends.py, part 4: 0 is always told from the ends alone, 0.75 is no idea.
Run:  python tools/join-grid/MixedGrid.py       (about 20 seconds)
"""
import numpy as np, itertools
from Ends import Grid
# each link has its own turn: a quarter, or an eighth with odds f. Exact odds of what a B node gives its three ports.
V=list(itertools.product((0,1),repeat=3))
def node(ts):
    R=[np.array([[np.cos(t),-np.sin(t)],[np.sin(t),np.cos(t)]]) for t in ts]
    P=np.array([(sum(np.prod([R[i][v[i],s] for i in range(3)]) for s in (0,1)))**2/2 for v in V]); assert abs(P.sum()-1)<1e-12; return P
Q,E8=np.pi/2,np.pi/4; tab={m:np.cumsum(node([E8 if b else Q for b in m])) for m in V}
Va=np.array(V); rng=np.random.default_rng(3)
def flips(g,f):
    m=rng.random((len(g.B),3))<f; r=rng.random(len(g.B)); idx=np.array([np.searchsorted(tab[tuple(int(x) for x in a)],q) for a,q in zip(m,r)]); v=Va[np.minimum(idx,7)]
    v=v^(v.sum(1)>=2)[:,None]            # up to all three at once, which moves no end
    return g.B[v.astype(bool)]
grids=[(Grid(L),n) for L,n in((6,500),(12,260),(18,110))]
print("odds of an eighth | hexagons with an end | lines lost, 6, 12, 18")
for f in(.05,.089,.091,.12,.16):
    d,out=[],[]
    for g,n in grids:
        bad=0
        for _ in range(n):
            fl=flips(g,f); s=sum((g.seams(*g.beside[e]) for e in fl),np.zeros(2,int)); x=g.ends(fl); w=np.flatnonzero(x); d.append(x.mean())
            if len(w): s=s+sum(g.way(a,b) for a,b in g.partners(w))
            bad+=(s%2).any()
        out.append(bad/n)
    print(f"  {f:.3f}   {np.mean(d):.3f}   ",np.round(out,3))
