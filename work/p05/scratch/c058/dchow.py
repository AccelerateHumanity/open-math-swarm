# dual Chow polynomial H*_M real-rootedness test on representable matroids
import itertools, random, sys
import numpy as np
from sympy import Poly, symbols, real_roots, sturm, div
x=symbols('x')
def rank_gf(vecs,p):
    rows=[list(v) for v in vecs]; r=0
    if not rows: return 0
    n=len(rows[0])
    for c in range(n):
        piv=None
        for i in range(r,len(rows)):
            if rows[i][c]%p: piv=i;break
        if piv is None: continue
        rows[r],rows[piv]=rows[piv],rows[r]
        inv=pow(rows[r][c],p-2,p)
        rows[r]=[(v*inv)%p for v in rows[r]]
        for i in range(len(rows)):
            if i!=r and rows[i][c]%p:
                f=rows[i][c]; rows[i]=[(a-f*b)%p for a,b in zip(rows[i],rows[r])]
        r+=1
    return r
def flats(cols,p):
    E=range(len(cols))
    rk=lambda S: rank_gf([cols[i] for i in S],p)
    def cl(S):
        r=rk(S); return frozenset(e for e in E if e in S or rk(list(S)+[e])==r)
    F0=cl([]); L={F0:rk(list(F0))}; todo=[F0]
    while todo:
        F=todo.pop()
        for e in E:
            if e not in F:
                G=cl(list(F)+[e])
                if G not in L: L[G]=rk(list(G)); todo.append(G)
    return L
def hstar(L):
    Fs=sorted(L,key=lambda F:L[F]); top=Fs[-1]; r=L[top]
    idx={F:i for i,F in enumerate(Fs)}
    le=lambda A,B: A<=B
    # mobius mu(F,W)
    n=len(Fs); mu={}
    for i,F in enumerate(Fs):
        mu[(F,F)]=1
        ups=[W for W in Fs if F<W]
        for W in sorted(ups,key=lambda W:L[W]):
            mu[(F,W)]=-sum(mu[(F,V)] for V in Fs if F<=V and V<W and (F,V) in mu)
    memo={}
    def chibarstar(F,G):
        rho=L[G]-L[F]
        # chi_FG(x)=sum mu(F,W) x^{rkG-rkW};  chi*(x)=(-x)^rho chi(1/x) = sum mu(F,W)(-1)^rho x^{rkW-rkF}
        c=[0]*(rho+1)
        for W in Fs:
            if F<=W<=G: c[L[W]-L[F]]+=mu[(F,W)]*(-1)**rho
        P=Poly(list(reversed(c)),x); q,rem=div(P,Poly(x-1,x)); assert rem.is_zero
        return q
    def H(F):
        if F==top: return Poly(1,x)
        if F in memo: return memo[F]
        s=Poly(0,x)
        for G in Fs:
            if F<G: s+=chibarstar(F,G)*H(G)
        memo[F]=s; return s
    return H(Fs[0]),r
def ok(P):
    d=P.degree()
    if d<=0: return True
    return len(real_roots(P))==d and all(rt<=0 for rt in real_roots(P))
# sanity
U24=[(1,0),(0,1),(1,1),(1,2)]
print(hstar(flats(U24,3))[0])
random.seed(int(sys.argv[1]) if len(sys.argv)>1 else 1)
cnt=0
for trial in range(100000):
    p=random.choice([2,3])
    r=random.choice([3,4,5]); n=random.randint(r+1, r+4)
    cols=[tuple(random.randrange(p) for _ in range(r)) for _ in range(n)]
    if rank_gf(cols,p)<r or any(all(v==0 for v in c) for c in cols): continue
    L=flats(cols,p)
    if len(L)>120: continue
    P,rr=hstar(L); cnt+=1
    if not ok(P): print('FAIL',p,cols,P,flush=True)
    if cnt%200==0: print('tested',cnt,flush=True)
