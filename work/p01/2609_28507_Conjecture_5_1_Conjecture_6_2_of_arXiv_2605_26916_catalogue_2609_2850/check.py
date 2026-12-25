"""Checks for the bijection Psi_m between lattice points of m R^v_tau and m R^v_{tau^op}.
1. all labelled preorders on n<=4 points: Psi_m is a bijection with inverse Psi_m (op), m<=3 (n<=3: m<=5)
2. independent of the gauge formula: membership in m R^v tested by linear programming (n<=3)
3. random posets/preorders on 5 points, m<=2
4. h* = sum_Z t^(n-|Z|) (1-t)^(|Z|+1) sum_M Omega_Z(M) t^M  compared with the direct count (n<=3)."""
import itertools, random
import numpy as np
from scipy.optimize import linprog
def preorders(n):
    off=[(i,j) for i in range(n) for j in range(n) if i!=j]
    for b in itertools.product((0,1),repeat=len(off)):
        r=[[i==j for j in range(n)] for i in range(n)]
        for (i,j),v in zip(off,b): r[i][j]=bool(v)
        if all(r[i][k] or not(r[i][j] and r[j][k]) for i in range(n) for j in range(n) for k in range(n)): yield r
def op(r): return [list(c) for c in zip(*r)]
def dg(r,x):
    n=len(x); h=[max(max(0,x[j]) for j in range(n) if r[i][j]) for i in range(n)]
    d=[h[i]-x[i] for i in range(n)]; return d,max(h)+sum(d)
def pts(r,m):
    n=len(r); return [x for x in itertools.product(range(-m,m+1),repeat=n) if dg(r,x)[1]<=m]
def psi(r,m,x):
    n=len(x); d,_=dg(r,x); k=m-sum(d)
    return tuple(max([0]+[k-x[j] for j in range(n) if r[j][i] and d[j]==0])-d[i] for i in range(n))
def test(r,m):
    A=pts(r,m); B=set(pts(op(r),m)); im={psi(r,m,x) for x in A}
    assert im==B and len(A)==len(B)
    assert all(psi(op(r),m,psi(r,m,x))==x for x in A)
    return len(A)
def lp(r,m,x):
    n=len(x); V=[tuple(-(i==j) for j in range(n)) for i in range(n)]
    for I in itertools.product((0,1),repeat=n):
        if any(I) and all(I[i] or not(I[j] and r[i][j]) for i in range(n) for j in range(n)): V.append(I)
    A=np.vstack([np.array(V,float).T,np.ones(len(V))]); b=list(x)+[m]
    return linprog(np.zeros(len(V)),A_eq=A,b_eq=b,bounds=(0,None),method='highs').status==0
def hstar(r,N):
    n=len(r); L=[len(pts(r,m)) for m in range(N)]
    for _ in range(n+1): L=[L[i]-(L[i-1] if i else 0) for i in range(N)]
    return L
def hform(r,N):
    n=len(r); tot=[0]*N
    for k in range(n+1):
        for Z in itertools.combinations(range(n),k):
            s=[sum(all(f[a]>=f[b] or not r[Z[a]][Z[b]] for a in range(k) for b in range(k)) for f in itertools.product(range(M+1),repeat=k)) for M in range(N)]
            for _ in range(k+1): s=[s[i]-(s[i-1] if i else 0) for i in range(N)]
            for i in range(N-(n-k)): tot[i+n-k]+=s[i]
    return tot
for n in (1,2,3,4):
    c=0
    for r in preorders(n):
        c+=1
        for m in range(0,6 if n<=3 else 4): test(r,m)
        if n<=3:
            assert hstar(r,6)==hform(r,6)
            for m in (1,2):
                for x in itertools.product(range(-m-1,m+2),repeat=n): assert lp(r,m,x)==(dg(r,x)[1]<=m)
    print("n",n,"preorders",c,"ok",flush=True)
random.seed(1)
for _ in range(60):
    n=5; r=[[i==j or random.random()<.2 for j in range(n)] for i in range(n)]
    for k in range(n):
        for i in range(n):
            for j in range(n): r[i][j]=r[i][j] or (r[i][k] and r[k][j])
    for m in (1,2): test(r,m)
print("random n=5 ok")
