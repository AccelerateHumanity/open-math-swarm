"""Independent check of the proof (own code, exact rational arithmetic).
1. symbolic check of the potential identity.
2. descent in exact arithmetic: for random finite A in Q^2 and x in conv A, run the exchange
   with t = nearest point of A to z, assert every claim, end with a,b in A such that
   |a+b-2x|^2 <= D2, where D2 = squared d(A) is replaced by the largest squared distance
   actually used in the run (a lower bound for d(A)^2, so the test is stronger).
3. d(A+A)/d(A) computed exactly-ish through Voronoi vertices (float), random sets."""
import random, itertools, math, sys
from fractions import Fraction as F
import sympy as sp
z=sp.symbols('z1:3');t=sp.symbols('t1:3');u=sp.symbols('u1:3')
n=lambda a:sum(i*i for i in a)
d=lambda a,b:[i-j for i,j in zip(a,b)]
lhs=n(t)-n([z[i]+t[i]-u[i] for i in(0,1)])-n(u)+n(z)
assert sp.expand(lhs-(n(d(t,z))-n(d(u,z))-n(d(t,u))))==0
print("identity ok")
def sub(a,b):return(a[0]-b[0],a[1]-b[1])
def add(a,b):return(a[0]+b[0],a[1]+b[1])
def n2(a):return a[0]*a[0]+a[1]*a[1]
def comb(c,v):return(sum(a*p[0] for a,p in zip(c,v)),sum(a*p[1] for a,p in zip(c,v)))
def nullvec(v):
    M=[[F(1)]*4,[p[0] for p in v],[p[1] for p in v]];M=[list(map(F,r)) for r in M]
    piv=[];r=0
    for c in range(4):
        k=next((i for i in range(r,3) if M[i][c]!=0),None)
        if k is None: continue
        M[r],M[k]=M[k],M[r];q=M[r][c];M[r]=[a/q for a in M[r]]
        for i in range(3):
            if i!=r and M[i][c]!=0:
                q=M[i][c];M[i]=[a-q*b for a,b in zip(M[i],M[r])]
        piv.append(c);r+=1
        if r==3:break
    f=next(c for c in range(4) if c not in piv);l=[F(0)]*4;l[f]=F(1)
    for i,c in enumerate(piv):l[c]=-M[i][f]
    return l if l[3]>=0 else [-a for a in l]
def run(A,v,lam,st):
    x=comb(lam,v);w=(2*x[0],2*x[1]);D2=F(0)
    def near(y):
        nonlocal D2
        a=min(A,key=lambda a:n2(sub(a,y)));D2=max(D2,n2(sub(a,y)));return a
    def finish(p):
        a=near(sub(w,p));r=n2(sub(add(p,a),w));assert r<=D2;return
    c=[2*a for a in lam]
    for i in range(3):
        if c[i]>=1:st['start']+=1;return finish(v[i])
    pot=lambda v:sum(map(n2,v))-n2(sub(add(add(v[0],v[1]),v[2]),w))
    k=0
    while True:
        assert sum(c)==2 and comb(c,v)==w and all(0<=a<=1 for a in c)
        zz=sub(add(add(v[0],v[1]),v[2]),w)
        assert zz==comb([1-a for a in c],v)
        t=near(zz)
        for i in range(3):
            o=[v[j] for j in range(3) if j!=i]
            if n2(sub(v[i],zz))<=D2:
                assert n2(sub(add(*o),w))<=D2;st['pair']+=1;st['max']=max(st['max'],k);return
        V=v+[t];C=c+[F(0)];l=nullvec(V)
        assert any(l) and sum(l)==0 and comb(l,V)==(0,0) and l[3]>=0
        r,m=min((((1 if l[i]>0 else 0)-C[i])/l[i],i) for i in range(4) if l[i]!=0)
        assert r>=0
        C=[a+r*b for a,b in zip(C,l)];assert all(0<=a<=1 for a in C) and sum(C)==2 and comb(C,V)==w
        if l[m]>0:
            assert C[m]==1;st['one']+=1;st['max']=max(st['max'],k);return finish(V[m])
        assert m<3 and C[m]==0
        old=pot(v);v=v[:];v[m]=t;c=C[:3];c[m]=C[3];assert pot(v)<old;k+=1;st['swap']+=1
random.seed(5);st=dict(start=0,pair=0,one=0,swap=0,max=0);N=0
for _ in range(20000):
    R=random.choice([2,3,6,20,1000]);k=random.randint(2,9)
    A=list({(F(random.randint(-R,R)),F(random.randint(-R//3,R//3))if random.random()<.5 else F(random.randint(-R,R))) for _ in range(k)})
    for _ in range(4):
        v=[random.choice(A) for _ in range(3)];q=[random.randint(0,30)for _ in range(3)]
        if sum(q)==0:continue
        run(A,v,[F(a,sum(q)) for a in q],st);N+=1
print("exact descents",N,st)
# 3: ratio, d(S)=max over conv S of distance to S: attained at Voronoi vertices in conv S
# or at crossings of bisectors with hull edges
import numpy as np
from scipy.spatial import ConvexHull,Voronoi,cKDTree
def dd(S):
    S=np.unique(np.round(S,12),axis=0);H=ConvexHull(S);T=cKDTree(S);c=[]
    V=Voronoi(S).vertices
    c.append(V[(V@H.equations[:,:2].T+H.equations[:,2]<=1e-9).all(1)])
    for a,b in H.simplices:
        p,q=S[a],S[b];e=q-p
        for i,j in itertools.combinations(range(len(S)),2):
            g=2*(S[j]-S[i]);h=S[j]@S[j]-S[i]@S[i];de=g@e
            if abs(de)>1e-12:
                s=(h-g@p)/de
                if 0<=s<=1:c.append((p+s*e)[None])
    return T.query(np.vstack(c))[0].max()
rng=np.random.default_rng(1);best=0
for _ in range(1500):
    A=rng.normal(size=(rng.integers(3,7),2))*[1,rng.choice([1,.3,.05])]
    S=(A[:,None]+A[None]).reshape(-1,2)
    best=max(best,dd(S)/dd(A))
print("max d(A+A)/d(A)",best)
