"""Three checks beside WholeSteps.java. Run: python TwoDetectors.py   (seconds)

Expected, written before the first run:
 1. Six boxes are too coarse. For a wave that has equal steps exactly, they give the same wrong energies as in WholeSteps.
 2. The five powers do not give equal steps whatever they are used on. For a size held by x^4 in place of x^2 they give its own, uneven ones.
 3. One piece of light, along 45 degrees between two detectors that are waves of links themselves: both find something in a share of cases that goes to 0 with the square of how strongly they are joined to
    the light. For a pulse that is a wave with one piece on average, the two go off independently.
Put in for 3: the squared rule for odds, and that a detector has gone off when it holds a piece.
"""
import numpy as np
from scipy.stats import norm
from scipy.linalg import eigh
E = 2*np.arcsinh(np.sin(np.pi/12)); K = np.exp(-(np.arange(6)+.0)*E)
def rates(A, B): return -np.log(np.sort(eigh(B, A, eigvals_only=True))[::-1])
x = np.linspace(-7, 7, 1401); h = x[1]-x[0]
def joint(t):
    r = np.exp(-E*t); return np.exp(-(x[:, None]**2+x[None]**2-2*r*x[:, None]*x[None])/(2*(1-r*r)))/(2*np.pi*np.sqrt(1-r*r))*h*h
lim = [-1.2, -.5, 0, .5, 1.2]; box = np.eye(6)[:, np.searchsorted(lim, x)]
w = norm.pdf(x)*h
print("1. equal steps exactly, E = %.4f. Six boxes, ticks 0-1:" % E, np.round(rates((box*w)@box.T, box@joint(1)@box.T)[1:5], 4))
print("   WholeSteps at b = 10 gave                            [0.5694 1.366  2.6362 4.605 ]")
# 2. a chain of ticks with weight exp(-(x-x')^2/2s - s V(x)); V = k x^2/2 and V = x^4/4
y = np.linspace(-6, 6, 1201); s = .2
for name, V in (("x^2", .25*y**2/2), ("x^4", .03*y**4)):
    T = np.exp(-(y[:, None]-y[None])**2/(2*s)-s*(V[:, None]+V[None])/2); l, v = np.linalg.eigh(T); l, v = l[::-1], v[:, ::-1]; T /= l[0]; true = -np.log(l[1:5]/l[0]); g = v[:, 0]
    sd = np.sqrt((g*g*y*y).sum()); P = np.array([(y/sd)**n*g for n in range(5)]); a = [P@np.linalg.matrix_power(T, 5*k)@P.T for k in (0, 1)]
    got = rates(a[0], a[1])[1:5]; print("2. held by %s: over the first, true" % name, np.round(true/true[0], 3), " from the five powers", np.round(got/got[0], 3))
# 3. four waves: light in y, light in z, detector y, detector z; joined size to size, as links are
n = 5; a = np.diag(np.sqrt(np.arange(1, n)), 1); I = np.eye(n); num = np.diag(np.arange(n))
def op(m, k):
    o = np.eye(1)
    for j in range(4): o = np.kron(o, m if j == k else I)
    return o
X = [op(a+a.T, k) for k in range(4)]; H0 = sum(op(num, k) for k in range(4)); none = np.zeros(n); none[0] = 1; one = np.zeros(n); one[1] = 1
def kron(*v):
    o = np.ones(1)
    for q in v: o = np.kron(o, q)
    return o
light = {"one piece": (kron(one, none)+kron(none, one))/np.sqrt(2)}
al = np.sqrt(.5); co = np.array([al**k/np.sqrt(np.prod(np.arange(1, k+1))) for k in range(n)]); co /= np.linalg.norm(co); light["a wave, one piece on average"] = kron(co, co)
go = op(np.eye(n)-np.diag(none), 2), op(np.eye(n)-np.diag(none), 3)
print("3. joined  light                          first goes off  both      both if independent")
for g in (.1, .05, .025, .0125):
    l, U = np.linalg.eigh(H0+g*(X[0]@X[2]+X[1]@X[3])); t = np.pi/2/g
    for nm, q in light.items():
        psi = U@(np.exp(-1j*l*t)*(U.T@kron(q, none, none))); p = abs(psi)**2; p1, p2, both = (np.diag(go[0])*p).sum(), (np.diag(go[1])*p).sum(), (np.diag(go[0])*np.diag(go[1])*p).sum()
        print("   %.4f  %-30s %.4f          %.5f   %.5f" % (g, nm, p1, both, p1*p2))
