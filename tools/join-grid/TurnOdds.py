"""Does counting graphs give the ladder of turns odds?

The turn by 1 in k is made of three constraints with whole numbers in their spare ports (Distinctions/TurnSize.lean):
    x + k = u,   u * w = 1 + k^2,   w + y = k
Each of those numbers is itself a graph without loops: a tree of + and * whose ports hold 0 or 1. Count all of them, each once.
Written differently counts as different: a+b and b+a, 1*1 and 1.  k = 0 is the quarter turn.

Run:  python tools/join-grid/TurnOdds.py       (a little over a minute)
"""
import numpy as np, math
from fractions import Fraction

def turn(k): return math.pi/2 if k == 0 else math.atan(1/k)
def p_of(t): return (math.cos(t)*math.sin(t))**2
def ends(p): return (1-(1-4*p)**3)/2

def counts(N, K, units=(0,1), ordered=True):
    """C[n][k]: trees with n units that come to k, for k <= K. Total[n]: all of them."""
    C = np.zeros((N+1, K+1)); tot = np.zeros(N+1)
    for u in units: C[1][u] += 1
    tot[1] = len(units)
    scale = 1/8 if len(units) == 2 else 1/4                      # kept small: C[n] is times scale^n
    C[1] *= scale; tot[1] *= scale
    divs = [[(d, k//d) for d in range(1, k+1) if k % d == 0] for k in range(K+1)]
    for n in range(2, N+1):
        for a in range(1, n):
            b = n-a
            if not ordered and a > b: continue
            A, B = C[a], C[b]
            conv = np.convolve(A, B)[:K+1]; prod = np.zeros(K+1)
            prod[0] = A[0]*tot[b] + tot[a]*B[0] - A[0]*B[0]
            for k in range(1, K+1): prod[k] = sum(A[i]*B[j] for i, j in divs[k])
            T = 2*tot[a]*tot[b]
            if not ordered and a == b:                           # pairs of the same size: half of them, and the doubled ones once more
                same_add = np.zeros(K+1); same_mul = np.zeros(K+1)
                h = np.arange(K+1); d = A*scale**0
                m = h[2*h <= K]; same_add[2*m] = D[a][m]; r = h[h*h <= K]; same_mul[r*r] = D[a][r]
                conv = (conv+same_add)/2; prod = (prod+same_mul)/2; T = (T + 2*Dt[a])/2
            C[n] += conv+prod; tot[n] += T
        if not ordered: D[n] = C[n]*scale**n; Dt[n] = tot[n]*scale**n
    return C, tot
D, Dt = {}, {}

def ladder(C, tot, n_total, K):
    """Odds of each k when all three numbers together use n_total units."""
    W = np.zeros(K+1)
    for k in range(K+1):
        two = np.convolve(C[:,k], C[:,k])[:n_total+1]
        m = C[:, 1+k*k]
        W[k] = sum(two[i]*m[n_total-i] for i in range(2, n_total) if n_total-i < len(m))
    return W/W.sum()

def show(name, W):
    m = sum(w*p_of(turn(k)) for k, w in enumerate(W))
    small = sum(w for k, w in enumerate(W) if k >= 4)
    print(f"  {name:44s}" + " ".join(f"{w:6.1%}" for w in W[:7]) + f"   k>=4 {small:7.2%}")

def limit(K, units=2):
    """Odds of a whole number when every open port is by a fair coin a unit or one more constraint, for units 0 and 1.
    P is for a tree that ends by itself, G for one that is very large."""
    P = np.zeros(K+1); P[0] = .5; P[1] = (3-5**.5)/2
    for k in range(2, K+1):
        rest = sum(P[i]*P[k-i] for i in range(1, k)) + sum(P[d]*P[k//d] for d in range(2, k) if k % d == 0)
        P[k] = rest/4/(1-.25*2*P[0]-.25*2*P[1])
    G = np.zeros(K+1)
    # 0: from + only 0+0, from * whenever either side is 0. All G together are 1.
    #   G0 = (2 G0 P0)/4 + (2 (G0 + P0 - G0 P0))/4  with P0 = 1/2
    G[0] = (2*P[0]/4)/(1 - 2*P[0]/4 - 2*(1-P[0])/4)
    for k in range(1, K+1):
        rest = 2*sum(G[i]*P[k-i] for i in range(0, k)) + 2*sum(G[d]*P[k//d] for d in range(1, k) if k % d == 0)
        G[k] = rest/4/(1-.25*2*P[0]-.25*2*P[1])
    return P, G

if __name__ == '__main__':
    K = 6; KK = 1+K*K
    P, G = limit(20000)
    print("PART 1. What a whole number costs. Units 0 and 1, every graph counted once")
    C, tot = counts(60, KK)
    print("  k                          " + " ".join(f"{k:8d}" for k in range(8)))
    for n in (5, 15, 30, 60): print(f"  share of graphs with {n:2d} units" + " ".join(f"{C[n][k]/tot[n]:8.4f}" for k in range(8)))
    print("  very many units (rule)     " + " ".join(f"{x:8.4f}" for x in G[:8]) + f"   all up to 20000: {G.sum():.4f}")
    print("  ends by itself, fair coins " + " ".join(f"{x:8.4f}" for x in P[:8]) + f"   all up to 20000: {P.sum():.4f}")
    print(f"  share of 0 is {P[0]}, of 1 is (3 - root 5)/2 = {P[1]:.6f}")
    C1, t1 = counts(60, KK, units=(1,))
    print("  unit 1 only:"); [print(f"  share of graphs with {n:2d} units" + " ".join(f"{C1[n][k]/t1[n]:8.4f}" for k in range(8))) for n in (5, 15, 30, 60)]

    print("\nPART 2. Odds of the turn 1 in k      k =     0      1      2      3      4      5      6")
    for n in (6, 12, 24, 48): show(f"units 0 and 1, {n} units in all", ladder(C, tot, n, K))
    kk = range(K+1)
    W = np.array([P[k]**2*P[1+k*k] for k in kk]); show("units 0 and 1, ends by itself, fair coins", W/W.sum())
    W = np.array([2*G[k]*P[k]*P[1+k*k] + P[k]**2*G[1+k*k] for k in kk]); show("units 0 and 1, very many units", W/W.sum())
    for n in (6, 12, 24, 48): show(f"unit 1 only, {n} units in all", ladder(C1, t1, n, K))
    D.clear(); Dt.clear(); D[1] = np.zeros(KK+1); D[1][:2] = 1/8**2; Dt[1] = 2/8**2
    C2, t2 = counts(60, KK, ordered=False)
    for n in (6, 12, 24, 48): show(f"units 0 and 1, a+b = b+a, {n} units", ladder(C2, t2, n, K))
