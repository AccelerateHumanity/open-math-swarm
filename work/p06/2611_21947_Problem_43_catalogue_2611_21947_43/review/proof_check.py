"""Independent recheck of the square/hexagon counterexample (exact, sympy) + numerics."""
from sympy import Rational as R, Matrix, symbols, simplify, Polygon, sqrt
import itertools, numpy as np
from scipy.optimize import linprog, minimize
def mat(k,c): return Matrix([[1,k,k],[c,c,0],[c,0,c]])   # u on (t,x0,x1)
A,B=mat(R(5,11),R(1)),mat(R(10,21),R(121,105))
print("dets",A.det(),B.det(),"norm",A[0,0],B[0,0])
def ap(M,p):
    w=M*Matrix([1,p[0],p[1]]); assert w[0]>0; return (w[1]/w[0],w[2]/w[0])
sq=[(1,1),(-1,1),(-1,-1),(1,-1)]; hx=[(1,0),(1,1),(0,1),(-1,0),(-1,-1),(0,-1)]
# vertices of hexagon recomputed from the inequalities
L=[((1,0),1),((-1,0),1),((0,1),1),((0,-1),1),((1,-1),1),((-1,1),1)]
V=set()
for (a,p),(b,q) in itertools.combinations(L,2):
    M=Matrix([a,b])
    if M.det():
        s=M.LUsolve(Matrix([p,q])); s=tuple(s)
        if all(l[0]*s[0]+l[1]*s[1]<=r for l,r in L): V.add(s)
assert V==set(hx); print("hexagon vertices ok")
def facets(P):                    # brute force: lines through two points with all others on one side
    F=[]
    for p,q in itertools.permutations(P,2):
        n=(p[1]-q[1],q[0]-p[0]); c=n[0]*p[0]+n[1]*p[1]
        if all(n[0]*z[0]+n[1]*z[1]<=c for z in P): F.append((n,c))
    return F
def sub(P,Q,l=1): return all(n[0]*z[0]+n[1]*z[1]<=l*c for z in P for n,c in facets(Q))
pd=[ap(A,p) for p in sq]; pc=[ap(B,p) for p in hx]
print("Phi(D)",pd); print("Psi(C)",pc)
print("Phi(D) in Psi(C):",sub(pd,pc)," Psi(C) in 1.21 Phi(D):",sub(pc,pd,R(121,100)))
print("least l, centre 0:",max((n[0]*z[0]+n[1]*z[1])/c for z in pc for n,c in facets(pd) if c>0))
# determinant lemma: |ad-bc| bilinear, so max over pairs of vertices of {|a|,|b|,|a+b|<=1}
H=[(1,0),(0,1),(-1,0),(0,-1),(1,-1),(-1,1)]
print("max det",max(abs(a*d-b*c) for (a,b) in H for (c,d) in H),"; 1.21^2 =",R(121,100)**2)
# d_BM numerically. Affine position (m,s): least l with D in a(C) in l*D+q  (translations free)
Hn=np.array(H and [(1,0),(0,1),(1,-1)],float)
def ratio(m):
    M=np.array(m).reshape(2,2)
    if abs(np.linalg.det(M))<1e-6: return 1e6
    N=Hn@np.linalg.inv(M); inn=np.abs(N@np.array(sq,float).T).max(); out=np.abs(M@np.array(hx,float).T).max()
    return inn*out
rng=np.random.default_rng(0); best=min(minimize(ratio,rng.normal(size=4),method="Nelder-Mead",options=dict(maxiter=4000,xatol=1e-10,fatol=1e-12)).fun for _ in range(200))
print("numerical d_BM (centred) ",best)
# Theorem 2 of the write-up: flag blow-up t->infinity, exact upper bound via the common triangle, square & hexagon
def seq(P,v0,e,n,t):              # e: y1 gradient, n: y2 gradient
    o=[]
    for p in P:
        d=(p[0]-v0[0],p[1]-v0[1]); y1=e[0]*d[0]+e[1]*d[1]; y2=n[0]*d[0]+n[1]*d[1]
        s=1+t*y1+t*t*y2; assert s>0; o.append((R(t*y1)/s,R(t*t*y2)/s))
    return o
for t in (10,100,1000,10000):
    p=seq(sq,(-1,-1),(1,0),(0,1),t); q=seq(hx,(-1,-1),(1,0),(0,1),t)
    # hexagon edge at (-1,-1): towards (0,-1): direction (1,0), inner normal (0,1)
    g=R(1,3); p=[(a-g,b-g) for a,b in p]; q=[(a-g,b-g) for a,b in q]
    l1=max((n[0]*z[0]+n[1]*z[1])/c for z in p for n,c in facets(q)); l2=max((n[0]*z[0]+n[1]*z[1])/c for z in q for n,c in facets(p))
    print("t",t,"d_pi <=",float(l1*l2))
