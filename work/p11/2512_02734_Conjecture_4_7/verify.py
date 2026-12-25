"""Checks for P = |x|^2|y|^2 - (1/9)(sum x)^2(sum y)^2 (needs numpy, scipy, sympy).
1. Exact: explicit six-square decomposition.  2. Numerical: best 5-square fit stalls, 6-square fit works.
3. Numerical, whole facet: random points of the open facet 1+2a+2b+4c=0, same test."""
import numpy as np, sympy as sp
from scipy.optimize import least_squares
x=sp.symbols('x1:4'); y=sp.symbols('y1:4')
def rot(v): return (sum(v)/sp.sqrt(3),(v[0]-v[1])/sp.sqrt(2),(v[0]+v[1]-2*v[2])/sp.sqrt(6))
X=rot(x); Y=rot(y)
six=[X[0]*Y[1],X[0]*Y[2],X[1]*Y[0]-X[2]*Y[1],X[2]*Y[0]+X[1]*Y[1],X[1]*Y[2],X[2]*Y[2]]
P=sum(t**2 for t in x)*sum(t**2 for t in y)-sp.Rational(1,9)*sum(x)**2*sum(y)**2
print("six squares, difference:",sp.expand(P-sum(f**2 for f in six)))
iu=[(i,k,j,l) for i in range(3) for k in range(i,3) for j in range(3) for l in range(j,3)]
def coef(G):
    return np.array([(G[i,j,k,l]+G[k,j,i,l]+G[i,l,k,j]+G[k,l,i,j])/4 for i,k,j,l in iu])
def target(a,b,c):
    G=np.empty((3,)*4)
    for i in range(3):
        for j in range(3):
            for k in range(3):
                for l in range(3): G[i,j,k,l]=[[1,b],[a,c]][i!=k][j!=l]
    return coef(G)
def best(t,r,n,rng):
    f=lambda z:coef(np.einsum('pij,pkl->ijkl',z.reshape(r,3,3),z.reshape(r,3,3)))-t
    return min(2*least_squares(f,rng.normal(size=9*r)*.5).cost for _ in range(n))
rng=np.random.default_rng(0)
print("P (monic, a=b=c=-1/8): r=5",best(target(-.125,-.125,-.125),5,30,rng)," r=6",best(target(-.125,-.125,-.125),6,10,rng))
V=np.array([[-.5,-.5,.25],[-.5,1,-.5],[1,-.5,-.5]])
for _ in range(5):
    p=rng.dirichlet([2,2,2])@V
    print("facet",p.round(3),"r=5",best(target(*p),5,15,rng)," r=6",best(target(*p),6,10,rng))
