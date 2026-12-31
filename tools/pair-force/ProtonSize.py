import numpy as np
rng=np.random.default_rng(1); n=400000; hc=197.327; S=440.
def star(r):
    a=np.linalg.norm(r[1]-r[2],axis=1);b=np.linalg.norm(r[0]-r[2],axis=1);c=np.linalg.norm(r[0]-r[1],axis=1)
    s=(a+b+c)/2; A=np.sqrt(np.maximum(s*(s-a)*(s-b)*(s-c),0)); q=a*a+b*b+c*c
    Y=np.sqrt(q/2+2*np.sqrt(3)*A); m=np.maximum(np.maximum(a,b),c)
    return np.where(m*m>=q-m*m+a*b*c/m, a+b+c-m, Y),a,b,c     # a corner of 120 degrees or more: two sides
# check: even triangle of side 1 gives sqrt(3); a flat one gives the two short sides
t=[np.array([[0,0,0.]]),np.array([[1,0,0.]]),np.array([[.5,3**.5/2,0]])]; print('check',star(t)[0],star([np.array([[0,0,0.]]),np.array([[1,0,0.]]),np.array([[2,.1,0]])])[0])
def three(A):   # trial wave exp(-b^2 (rho^2+lam^2)/2), b=1, lengths in 1/b
    rho,lam=rng.normal(0,2**-.5,(2,n,3)); r=[rho/2**.5+lam/6**.5,-rho/2**.5+lam/6**.5,-2*lam/6**.5]
    Y,a,b,c=star(r); T=3*np.sqrt(1/3)*np.sqrt(8/np.pi); return T-A*np.mean(1/a+1/b+1/c),Y.mean(),1.
def two(A):     # r of the pair, p var 1/2; each at r/2 from the middle
    r=np.linalg.norm(rng.normal(0,2**-.5,(n,3)),axis=1); return 2*np.sqrt(.5)*np.sqrt(8/np.pi)-A*np.mean(1/r),r.mean(),np.sqrt(np.mean(r**2))/2
# against a direct search for the best meeting point, on 40 random triangles
from scipy.optimize import minimize
P=rng.normal(size=(3,40,3)); Y=star(P)[0]; best=[min(minimize(lambda x:sum(np.linalg.norm(x-P[i,j]) for i in range(3)),x0,method='Nelder-Mead',options=dict(xatol=1e-9,fatol=1e-11,maxiter=4000)).fun for x0 in (P[:,j].mean(0),P[0,j],P[1,j],P[2,j])) for j in range(40)]
print('largest difference from a direct search %.1e'%np.abs(Y-best).max())
for name,f,As in (('three',three,(0,.123)),('pair',two,(0,.26))):
    for A in As:
        k,l,s=f(A); beta=np.sqrt(l/k); print(name,'close pull %.3f'%A,'mass %.2f sqrtK = %.0f MeV'%(2*np.sqrt(k*l),2*np.sqrt(k*l)*S),'rms radius %.2f fm'%(s/beta*hc/S),'mass x radius %.2f'%(2*np.sqrt(k*l)*s/beta))
print('nature: proton 938 MeV, 0.84 fm, product %.2f; pion 139.6, 0.66, %.2f; kaon 494, 0.56, %.2f; rho 775'%(938.3*.84/hc,139.6*.66/hc,494*.56/hc)); print('electron 1/m = %.0f fm'%(hc/.511))
