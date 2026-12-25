"""Conjectural sharp order inequality: for symmetric C of rank n-q and every derangement pi,
 sum_u P(kappa(u,pi u)=1) >= q(q-1)/(n-1), random order of V. Exact over all orders, min over pi."""
import random, itertools, sys, math
import numpy as np
from scipy.optimize import linear_sum_assignment
P=10007
def rk(M):
    M=[list(r) for r in M]; r=0
    if not M or not M[0]: return 0
    for c in range(len(M[0])):
        k=next((i for i in range(r,len(M)) if M[i][c]%P),None)
        if k is None: continue
        M[r],M[k]=M[k],M[r]; inv=pow(M[r][c],-1,P)
        for i in range(r+1,len(M)):
            f=M[i][c]*inv%P
            if f: M[i]=[(x-f*y)%P for x,y in zip(M[i],M[r])]
        r+=1
    return r
def kbar(C):
    n=len(C); full=1<<n; c={}
    def r(A,B):
        if A<B: A,B=B,A
        if (A,B) not in c:
            c[A,B]=rk([[C[i][j] for j in range(n) if B>>j&1] for i in range(n) if A>>i&1]) if B else 0
        return c[A,B]
    K=np.zeros((n,n)); f=math.factorial
    # u at position i<j position of v: A=before u, B=before v contains A+u
    for u in range(n):
        for v in range(n):
            if u==v: continue
            rest=[w for w in range(n) if w not in(u,v)]
            t=0
            for lab in itertools.product(range(3),repeat=n-2):
                a=lab.count(0); b=lab.count(1); d=lab.count(2)
                A=sum(1<<w for w,l in zip(rest,lab) if l==0); B=A|1<<u|sum(1<<w for w,l in zip(rest,lab) if l==1)
                if r(A|1<<u,B|1<<v)==r(A,B): t+=f(a)*f(b)*f(d)
            K[u,v]+=t/f(n); K[v,u]+=t/f(n)
    return K
def val(C):
    n=len(C); p=rk(C); q=n-p
    K=kbar(C); W=K+10*np.eye(n)
    a,b=linear_sum_assignment(W)
    return W[a,b].sum()-q*(q-1)/(n-1),p,b
def gen(n,diag):
    t=random.random()
    k=random.randint(1,n-1)
    lo=random.choice([1,2,P-1])
    U=[[random.randint(0,lo) if random.random()<.8 else 0 for _ in range(k)] for _ in range(n)]
    S=[[0]*k for _ in range(k)]
    for i in range(k):
        for j in range(i+1): S[i][j]=S[j][i]=random.randint(0,lo) if random.random()<.7 else 0
    C=[[sum(U[i][a]*S[a][b]*U[j][b] for a in range(k) for b in range(k))%P for j in range(n)] for i in range(n)]
    if t<.4:
        C=[[0]*n for _ in range(n)]
        for i in range(n):
            for j in range(i): C[i][j]=C[j][i]=random.randint(0,lo) if random.random()<.6 else 0
    if t>.7: # graph blow-up type (twins)
        m=random.randint(2,n); cl=[random.randrange(m) for _ in range(n)]
        B=[[0]*m for _ in range(m)]
        for i in range(m):
            for j in range(i): B[i][j]=B[j][i]=random.randint(0,1)
        C=[[B[cl[i]][cl[j]] for j in range(n)] for i in range(n)]
    if not diag:
        for i in range(n): C[i][i]=0
    return C
import time
T=time.time(); best={}
random.seed(int(sys.argv[1])); lim=float(sys.argv[2])
while time.time()-T<lim:
    n=random.choice([3,4,4,5,5,6]); dg=random.random()<.3
    C=gen(n,dg); 
    if rk(C) in (0,n): continue
    x,p,b=val(C)
    # local search
    for _ in range(15 if n<6 else 5):
        D=[r[:] for r in C]; i=random.randrange(n); j=random.randrange(n)
        if i==j and not dg: continue
        D[i][j]=D[j][i]=random.choice([0,1,random.randrange(P)])
        if rk(D) in (0,n): continue
        y,p2,b2=val(D)
        if y<=x: C,x,p,b=D,y,p2,b2
    key=(n,p,dg)
    if key not in best or x<best[key][0]-1e-9: best[key]=(x,C,list(b))
for k in sorted(best): print(k,round(best[k][0],5),best[k][1:] )
