"""What would defects do to a large number of atoms? Here the theory can be held against a measurement.

An atom decays by N routes of equal pull. Each route passes L links that are its own, and a share d of all links are eighths of a turn. An eighth on a route gives -1 in half of all cases.
The rate of one atom is ((sum of signs)/N)^2, in units of the rate without marks. If the marks near an atom stay as they are, atoms of one kind have different rates. The fast ones go first, so the half-life of a sample gets longer with age.
Measured: Norman, Gazes, Crane and Bennett, "Tests of the Exponential Decay Law at Short and Long Times", Phys. Rev. Lett. 60, 2246 (1988), preprint LBL-24562, Table II. Four samples of manganese-56, each with a half-life fitted over its own range of ages.
Put in by hand: that a decay of this kind (beta) has routes like those of light. The theory does not say so.
Run:  python -B tools/join-grid/ManyAtoms.py       (a few seconds)
"""
from math import comb
import numpy as np
LN2 = np.log(2)
WINDOWS = ((.3, 13, 2.583, .008), (11, 22, 2.585, .005), (20, 33, 2.576, .005), (34, 45, 2.573, .019))      # ages in half-lives, half-life in hours, error

def rates(N, q):
    """The possible rates and the share of atoms with each. q: share of routes with -1."""
    k = np.arange(N+1); return (1-2*k/N)**2, np.array([comb(N, i)*q**i*(1-q)**(N-i) for i in k])

def marked(L, d): return (1-(1-d)**L)/2

def activity(ts, r, p, m=0.):
    """m: how often in a half-life the marks near an atom are drawn anew."""
    if m == 0: return (np.exp(-LN2*np.outer(ts, r))*(p*r)).sum(1)
    s = np.sqrt(p); k = p > 1e-300; s, r = s[k], r[k]; M = -LN2*np.diag(r)-m*np.eye(len(r))+m*np.outer(s, s); w, V = np.linalg.eigh(M)
    return ((np.exp(np.outer(ts, w))*(s @ V)) @ (V.T @ (s*r)))

def halflives(r, p, m=0.):
    """What a fit of a single exponential gives in each range, weighted by counts."""
    out = []
    for a, b, _, _ in WINDOWS:
        t = np.linspace(a, b, 60); A = activity(t, r, p, m); w = A/A.sum(); y = np.log(A); tm = (w*t).sum(); out.append(-LN2*(w*(t-tm)**2).sum()/(w*(t-tm)*(y-(w*y).sum())).sum())
    return np.array(out)

H, ERR = np.array([x[2] for x in WINDOWS]), np.array([x[3] for x in WINDOWS])
def misfit(h):
    """Sum of squared misses over the errors, with the half-life itself free."""
    c = (H*h/ERR**2).sum()/(h*h/ERR**2).sum(); return (((H-c*h)/ERR)**2).sum()
BASE = misfit(np.ones(4)); LIMIT = BASE+3.84                         # 95%, one number more than the plain law
fits = lambda N, q, m=0.: misfit(halflives(*rates(N, q), m)) < LIMIT

def largest(N):
    lo, hi = -30., -1.
    for _ in range(40): mid = (lo+hi)/2; lo, hi = (mid, hi) if fits(N, 10.**mid) else (lo, mid)
    return 10.**lo

if __name__ == '__main__':
    d = 6e-4; print(f"Plain exponential against the four measured half-lives: misfit {BASE:.2f} for 3 free numbers. Ruled out here: above {LIMIT:.2f}")
    print("\nPART 1. Any cause: rates with a bell-shaped spread s around their mean")
    def spread(s): r = np.linspace(1-5*s, 1+5*s, 2001); p = np.exp(-((r-1)/s)**2/2); return misfit(halflives(r, p/p.sum())) < LIMIT
    lo, hi = 1e-4, .1
    for _ in range(40): mid = (lo+hi)/2; lo, hi = (mid, hi) if spread(mid) else (lo, mid)
    print(f"  largest spread that fits: {lo:.2%}")
    print(f"\nPART 2. Marks that stay. {d:.2%} of links are eighths, one link on each route. Half-life in the four ranges, as a multiple of the first")
    for N in (2, 3, 4, 10, 20, 30, 50, 100): h = halflives(*rates(N, marked(1, d))); print(f"  {N:4d} routes: {'  '.join(f'{x:7.4f}' for x in h/h[0])}   misfit {misfit(h):10.3g}   {'fits' if fits(N, marked(1, d)) else 'ruled out'}")
    print("  (two routes: an atom with one mark never decays, so the sample only looks smaller)")
    print("\nPART 3. Largest share of links that can be eighths, one link on each route")
    for N in (3, 4, 5, 10, 20, 30, 50, 100, 300): print(f"  {N:4d} routes: {2*largest(N):.1e}   (counted: {d:.0e})")
    print("\nPART 4. Fewest routes that fit, if each passes L links")
    for L in (1, 3, 10, 30, 100): print(f"  L = {L:4d}: {next((N for N in range(3, 1001) if fits(N, marked(L, d))), 'more than 1000')}")
    print("\nPART 5. Marks that change: how often in a half-life they must be drawn anew, one link on each route")
    for N in (3, 4, 10, 20):
        lo, hi = -4., 3.
        for _ in range(30): mid = (lo+hi)/2; lo, hi = (lo, mid) if fits(N, marked(1, d), 10.**mid) else (mid, hi)
        print(f"  {N:4d} routes: {10**hi:.2g}")
    print("\nPART 6. Light that stays one beam: links it can cross before its routes are scrambled (one route against another, average sign (1-d)^L)")
    print(f"  half is left after {np.log(.5)/np.log(1-d):.0f} links that only one of two routes takes. For 1 km of such links with half left, a link is {1000/(np.log(.5)/np.log(1-d)):.2f} m or longer. Or for links of 1e-10 m, at most {np.log(2)/1e13:.0e} of them are eighths")
