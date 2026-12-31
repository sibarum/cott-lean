"""Checks TurnOdds.py against graphs written out one by one, and changes the choices it makes: how often a constraint is a +, and how often a unit is 0.
Run:  python tools/join-grid/TurnOddsCheck.py
"""
import numpy as np, collections, itertools, math
import TurnOdds as T
# 1 brute force: real written trees
def trees(n,units,ordered,trivial=True,memo={}):
    key=(n,units,ordered,trivial)
    if key in memo: return memo[key]
    out={}
    if n==1: out={str(u):u for u in units}
    for a in range(1,n):
        for (s,x),(t,y) in itertools.product(trees(a,units,ordered,trivial).items(),trees(n-a,units,ordered,trivial).items()):
            if not ordered and s>t: s2,t2=t,s
            else: s2,t2=s,t
            for o in '+*':
                if not trivial and ((o=='+' and (x==0 or y==0)) or (o=='*' and (x in(0,1) or y in(0,1)))): continue
                out[f'({s2}{o}{t2})']=x+y if o=='+' else x*y
    memo[key]=out; return out
KK=37
for units in((0,1),(1,)):
    C,tot=T.counts(7,KK,units); sc=1/8 if len(units)==2 else 1/4
    print("ordered",units,all(np.allclose([C[n][k]/sc**n for k in range(KK+1)],[collections.Counter(trees(n,units,True).values())[k] for k in range(KK+1)]) for n in range(1,7 if len(units)==2 else 8)))
T.D.clear();T.Dt.clear();T.D[1]=np.zeros(KK+1);T.D[1][:2]=1/64;T.Dt[1]=2/64
C,tot=T.counts(7,KK,ordered=False); print("a+b=b+a",all(np.allclose([C[n][k]*8**n for k in range(KK+1)],[collections.Counter(trees(n,(0,1),False).values())[k] for k in range(KK+1)]) for n in range(1,7)))
# 2 vary choices in the fair-coin form: share of + among constraints, and of 0 among units
def fair(plus,zero,K=5):
    b=1-plus; P=np.zeros(2+K*K); f=lambda p:zero/2+.5*(plus*p*p+b*(2*p-p*p))
    p=0
    for _ in range(4000): p=f(p)
    P[0]=p; q=0
    for _ in range(4000): q=(1-zero)/2+.5*(2*plus*P[0]*q+b*q*q)
    P[1]=q
    for k in range(2,len(P)):
        r=plus*sum(P[i]*P[k-i] for i in range(1,k))+b*sum(P[d]*P[k//d] for d in range(2,k) if k%d==0)
        P[k]=.5*r/(1-plus*P[0]-b*P[1])
    W=np.array([P[k]**2*P[1+k*k] for k in range(K+1)]); return P,W/W.sum()
print("share of +, share of unit 0 -> odds k=0,1,2, >=3")
for plus in(.25,.5,.75):
    for zero in(.25,.5,.75): P,W=fair(plus,zero); print(f"  {plus} {zero}: ",np.round(W[:3],4),f"{W[3:].sum():.4f}")
