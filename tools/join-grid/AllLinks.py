"""Every link without loops, of any length, each counted once: which of them keep opposites, and how far do they turn?

A graph of + and * with two open ports and no loop is a row of constraints, each with a tree in its third port. The tree's value c gives the step
    + :  x -> x + c,  x - c,  c - x          * :  x -> x c,  x / c,  c / x
according to which port it sits in. The leaves of the trees hold 0 or 1. The size is the number of leaves.
Two versions of the trees: "whole" only adds and multiplies; "all" lets every constraint be used from any of its three ports, so it subtracts and
divides too, and then nothing without loops is left out. A tree that comes to 0/0 fixes nothing and is left out, as is a link that forgets its value.

Where a link keeps opposites it is a turn or a mirror. Up to the four ways to join (nothing, quarter, two mirrors) only an angle from 0 to an eighth is left:
0 is one of the four ways, 1/1 an eighth. In a grid a link that is crossed or opposite moves a line for certain, and one with an eighth in it half the time.
Run:  python tools/join-grid/AllLinks.py whole|all  largest_size
"""
import sys, collections, time
from math import gcd
from fractions import Fraction
D = collections.defaultdict

def norm2(p, q):
    if p == 0 and q == 0: return None
    g = gcd(p, q); p //= g; q //= g
    return (-p, -q) if q < 0 or (q == 0 and p < 0) else (p, q)

def trees(N, kind):
    T = [None, {(0,1): 1, (1,1): 1}]
    for n in range(2, N+1):
        t = D(int)
        for a in range(1, n):
            for (p, q), x in T[a].items():
                for (r, s), y in T[n-a].items():
                    w = x*y
                    v = norm2(p*s+r*q, q*s)
                    if v: t[v] += w
                    v = norm2(p*r, q*s)
                    if v: t[v] += w
                    if kind == 'all':
                        v = norm2(p*s-r*q, q*s)
                        if v: t[v] += 2*w
                        v = norm2(p*s, q*r)
                        if v: t[v] += 2*w
        T.append(dict(t))
    return T

def norm4(a, b, c, d):
    g = gcd(gcd(a, b), gcd(c, d))
    if a < 0 or (a == 0 and (b < 0 or (b == 0 and c < 0))): g = -g
    return (a//g, b//g, c//g, d//g)

def steps(T):
    S = [None]
    for t in T[1:]:
        s = D(int)
        for (p, q), w in t.items():
            if q == 0: continue
            for m in ((q,p,0,q), (q,-p,0,q), (-q,p,0,q)): s[norm4(*m)] += w
            if p:
                for m in ((p,0,0,q), (q,0,0,p), (0,p,q,0)): s[norm4(*m)] += w
        S.append(dict(s))
    return S

def times(A, B): return norm4(A[0]*B[0]+A[1]*B[2], A[0]*B[1]+A[1]*B[3], A[2]*B[0]+A[3]*B[2], A[2]*B[1]+A[3]*B[3])

def rows(N, S):
    """F[n]: links with n leaves, by what they do."""
    F = [{(1,0,0,1): 1}]
    for n in range(1, N+1):
        f = D(int)
        for m in range(1, n+1):
            for A, x in F[n-m].items():
                for B, y in S[m].items(): f[times(B, A)] += x*y
        F.append(dict(f))
    return F

def angle(M):
    """The tangent of what is left of the turn, from 0 to 1. For 0 the name of the way: same, mirror (-x), crossed (1/x), opposite (-1/x)."""
    a, b, c, d = M
    if c == 0: return 'same' if a == d else 'mirror'
    if a == 0: return 'crossed' if b == c else 'opposite'
    return Fraction(min(abs(a), abs(c)), max(abs(a), abs(c)))

def keeping(n, F, S):
    """Links with n leaves that keep opposites, without writing out all links with n leaves. Cut each where it first has half of them."""
    h = (n+1)//2; left = D(lambda: D(int))
    for a in range(0, h):
        for m in range(h-a, n-a+1):
            for A, x in F[a].items():
                for B, y in S[m].items(): left[a+m][times(B, A)] += x*y
    out = D(int)
    for k, L in left.items():
        by = D(list)
        for (a,b,c,d), x in L.items():                              # what comes first: A A^T
            p, q, r = a*a+b*b, a*c+b*d, c*c+d*d; g = gcd(gcd(p, q), r); by[(p//g, q//g, r//g)].append(((a,b,c,d), x))
        for (a,b,c,d), y in F[n-k].items():                         # what comes after: B^T B has to undo it
            p, q, r = a*a+c*c, a*b+c*d, b*b+d*d; g = gcd(gcd(p, q), r)
            for A, x in by.get((r//g, -q//g, p//g), ()):
                M = times((a,b,c,d), A); out[angle(M)] += x*y
    return out

def report(kind, N):
    t0 = time.time(); T = trees(N, kind); S = steps(T); F = rows(N//2, S)
    tot = [1] + [sum(s.values()) for s in S[1:]]; row = [1]
    for n in range(1, N+1): row.append(sum(tot[m]*row[n-m] for m in range(1, n+1)))
    print(f"{kind}: size, share of links that keep opposites, then of those: same, mirror, crossed, opposite, an eighth, any other turn | a line is moved, hexagons with an end")
    res = {}
    for n in range(1, N+1):
        k = keeping(n, F, S); s = sum(k.values()); res[n] = k; g = lambda v: k.get(v, 0)/s
        e = g(Fraction(1)); rest = sum(v for a, v in k.items() if isinstance(a, Fraction) and a != 1)/s
        other = sum(v*float(a*a/(1+a*a)) for a, v in k.items() if isinstance(a, Fraction) and a != 1)/s
        m = g('crossed') + g('opposite') + e/2 + other             # the last is only a bound: these are rare
        print(f"  {n:2d}  {s/row[n]:8.5f}   {g('same'):8.3%} {g('mirror'):8.3%} {g('crossed'):8.3%} {g('opposite'):8.3%} {e:9.4%} {rest:9.5%} | {m:7.3%} {(1-(1-2*m)**6)/2:7.2%}", flush=True)
    print(f"  ({time.time()-t0:.0f} s)"); return res, F

if __name__ == '__main__': report(sys.argv[1], int(sys.argv[2]))
