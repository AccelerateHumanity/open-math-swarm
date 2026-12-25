# C = conv of 6 lattice points (doubled coordinates): exact volume, exact max |det| over width<=1 functionals, independent random descent
from fractions import Fraction as F
import itertools, numpy as np
from scipy.spatial import ConvexHull
from scipy.optimize import minimize
P=[(0,0,0),(2,0,0),(0,2,0),(0,0,2),(1,-1,0),(0,-1,1)]
sub=lambda a,b:tuple(x-y for x,y in zip(a,b)); dot=lambda a,b:sum(x*y for x,y in zip(a,b))
cr=lambda a,b:(a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
A=np.array(P,float); H=ConvexHull(A)
vol=sum(abs(F(dot(cr(sub(P[i],P[0]),sub(P[j],P[0])),sub(P[k],P[0])),6)) for i,j,k in H.simplices)
E=[sub(a,b) for a,b in itertools.combinations(P,2)]; U=set()
for a,b in itertools.combinations(E,2):
    n=cr(a,b)
    if any(n):
        h=[dot(n,x) for x in P]; w=max(h)-min(h); n=tuple(F(x,w) for x in n); U.add(max(n,tuple(-x for x in n)))
md=max(abs(dot(cr(a,b),c)) for a,b,c in itertools.combinations(U,3))
print('vertices',len(H.vertices),'vol',vol,'min vol P',1/md,'ratio',1/md/vol)
rng=np.random.default_rng(0)
def g(u):  # scale invariant: rows normalised first, so u->0 cannot trick the guard against det=0
    u=u.reshape(3,3); u=u/np.linalg.norm(u,axis=1,keepdims=True); d=abs(np.linalg.det(u))
    return np.prod(np.ptp(A@u.T,axis=0))/d if d>1e-9 else 1e9
print('random descent min ratio',min(minimize(g,rng.normal(size=9),method='Nelder-Mead',options=dict(maxiter=6000,maxfev=6000,xatol=1e-10,fatol=1e-12)).fun for _ in range(300))/float(vol))
