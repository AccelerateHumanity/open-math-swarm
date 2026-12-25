# kappa(R) and N(B_R) for R=2,3 (4): shave vertices from the full disc; canonical form under GL(2,Z)-affine maps.
import sys
from math import gcd
def verts(pts):
    pts=sorted(pts)
    def half(ps):
        h=[]
        for p in ps:
            while len(h)>1 and (h[-1][0]-h[-2][0])*(p[1]-h[-2][1])-(h[-1][1]-h[-2][1])*(p[0]-h[-2][0])<=0:h.pop()
            h.append(p)
        return h
    return half(pts)[:-1]+half(pts[::-1])[:-1]
def eg(a,b):
    if b==0:return (1,0) if a>0 else (-1,0)
    x,y=eg(b,a%b); return y,x-(a//b)*y
def canon(V):
    best=None;n=len(V)
    for W in (V,[(-x,y) for x,y in V][::-1]):
        for i in range(n):
            U=[(W[(i+j)%n][0]-W[i][0],W[(i+j)%n][1]-W[i][1]) for j in range(n)]
            a,b=U[1];g=gcd(a,b);a//=g;b//=g;s,t=eg(a,b)
            if s*a+t*b<0:s,t=-s,-t
            U=[(s*x+t*y,a*y-b*x) for x,y in U]
            k=U[2][0]//U[2][1]
            U=tuple((x-k*y,y) for x,y in U)
            if best is None or U<best:best=U
    return best
def run(R):
    P=[(x,y) for x in range(-R,R+1) for y in range(-R,R+1) if x*x+y*y<=R*R]
    ix={p:i for i,p in enumerate(P)}
    lev={(1<<len(P))-1};N=0;C=set()
    while lev:
        nx=set()
        for m in lev:
            S=[P[i] for i in range(len(P)) if m>>i&1]
            V=verts(S)
            if len(V)<3:continue
            N+=1;C.add(canon(V))
            for v in V:nx.add(m&~(1<<ix[v]))
        lev=nx
    print("R",R,"N",N,"kappa",len(C),flush=True)
for R in map(int,sys.argv[1:]):run(R)
