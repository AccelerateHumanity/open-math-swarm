"""Independent referee check: h-vectors from the zeta product, e_{n,k} from the generating function (not the recursion),
random nonnegative combinations, and direct chain counts for H3 and F4 (real reflection matrices) and reducible A1xH3, A2xB2."""
import random
from math import comb, prod, cos, pi
from fractions import Fraction as F
import numpy as np
def num(vals,n): # numerator of sum vals[m]x^m over (1-x)^(n+1)
    return [sum((-1)**i*comb(n+1,i)*vals[s-i] for i in range(s+1)) for s in range(n+1)]
def ok(h):
    r=len(h)-1
    return all(x>0 for x in h) and all(F(h[i],h[r-i])<=F(h[i+1],h[r-i-1]) for i in range(r))
def e(n): return [num([m**k*(m+1)**(n-k) for m in range(n+1)],n) for k in range(n+1)]
for n in range(1,23):
    p=e(n); g=lambda k,s: p[k][s] if 0<=s<=n else 0
    assert p[n]==[0]+p[0][:-1] and all(x>0 for x in p[0][:n])
    for k in range(n+1):
        for l in range(n+1):
            for s in range(-2,n+1):
                assert g(l,s+2)*g(k,s)<=g(l,s+1)*g(k,s+1)
                if k<=l: assert g(l,s)*g(k,s+1)<=g(k,s)*g(l,s+1)
    for _ in range(30): # Step 4 with arbitrary c>=0, c_0=1, c_n=0
        c=[1]+[random.choice([0,1,random.randint(0,10**6)]) for _ in range(n-1)]+[0]
        assert ok([sum(c[k]*p[k][s] for k in range(n+1)) for s in range(n)])
print('lemmas ok n<=22')
def degs():
    T={}
    for n in range(1,26): T['A%d'%n]=list(range(2,n+2))
    for n in range(2,26): T['B%d'%n]=list(range(2,2*n+1,2))
    for n in range(4,26): T['D%d'%n]=sorted(list(range(2,2*n-1,2))+[n])
    T.update(H3=[2,6,10],H4=[2,12,20,30],F4=[2,6,8,12],E6=[2,5,6,8,9,12],E7=[2,6,8,10,12,14,18],E8=[2,8,12,14,18,20,24,30])
    for m in list(range(5,60)): T['I%d'%m]=[2,m]
    return T
T=degs()
def hz(names):
    n=sum(len(T[a]) for a in names)
    v=[]
    for m in range(n+1):
        z=F(1)
        for a in names:
            for d in T[a]: z*=F(m*max(T[a])+d,d)
        assert z.denominator==1; v.append(int(z))
    h=num(v,n); assert h[-1]==0
    return h[:-1]
for a in T: assert ok(hz([a])),a
for _ in range(3000):
    nm=[random.choice(list(T)) for _ in range(random.randint(2,5))]
    if sum(len(T[a]) for a in nm)<=30: assert ok(hz(nm)),nm
print('types ok; H3,F4,E8',hz(['H3']),hz(['F4']),hz(['E8']))
# direct: Coxeter matrix -> geometric representation
def direct(edges,n):
    M=np.eye(n)
    for (i,j),m in edges.items(): M[i,j]=M[j,i]=-cos(pi/m)
    S=[]
    for i in range(n):
        s=np.eye(n); s[i,:]-=2*M[i,:]; S.append(s)
    key=lambda A: tuple(np.round(A,4).ravel()+0.0)
    refl={key(s):s for s in S}; todo=list(S)
    while todo:
        t=todo.pop()
        for s in S:
            u=s@t@s
            if key(u) not in refl: refl[key(u)]=u; todo.append(u)
    R=list(refl.values()); c=np.eye(n)
    for s in S: c=c@s
    rk=lambda A: np.linalg.matrix_rank(A-np.eye(n),tol=1e-6)   # Carter: absolute length = codim of fixed space
    lev=[{key(np.eye(n)):np.eye(n)}]
    for d in range(1,n+1):
        nx={}
        for A in lev[-1].values():
            for t in R:
                B=A@t
                if key(B) not in nx and rk(B)==d and rk(np.linalg.inv(B)@c)==n-d: nx[key(B)]=B
        lev.append(nx)
    el=[(d,A) for d in range(1,n) for A in lev[d].values()]
    N=len(el); inv=[np.linalg.inv(A) for _,A in el]
    up=[[j for j in range(N) if el[j][0]>el[i][0] and rk(inv[i]@el[j][1])==el[j][0]-el[i][0]] for i in range(N)]
    f=[1]; cur=[1]*N
    while any(cur):
        f.append(sum(cur)); nw=[0]*N
        for i in range(N):
            for j in up[i]: nw[j]+=cur[i]
        cur=nw
    D=n-1; h=[0]*n
    for i,x in enumerate(f):
        for j in range(D-i+1): h[i+j]+=x*(-1)**j*comb(D-i,j)
    return h,len(R),N+2
for nm,ed,n in ((['H3'],{(0,1):5,(1,2):3},3),(['F4'],{(0,1):3,(1,2):4,(2,3):3},4),(['A1','H3'],{(1,2):5,(2,3):3},4),(['A2','B2'],{(0,1):3,(2,3):4},4),(['H4'],{(0,1):5,(1,2):3,(2,3):3},4)):
    h=direct(ed,n); print(nm,h,hz(nm)); assert h[0]==hz(nm)
print('all ok')
