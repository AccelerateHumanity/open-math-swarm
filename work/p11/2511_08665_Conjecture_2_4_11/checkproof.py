"""Checks every numbered claim of the write-up on all pairs of spiders with n<=N."""
import sys
from p4types import parts,data,full4
from collections import defaultdict
from functools import lru_cache
from math import comb
def pm(p,q):
    r=[0]*(len(p)+len(q)-1)
    for i,a in enumerate(p):
        if a:
            for j,b in enumerate(q): r[i+j]+=a*b
    return r
def pa(*ps):
    r=[0]*max(map(len,ps))
    for p in ps:
        for i,a in enumerate(p): r[i]+=a
    return r
def sh(p,k): return [0]*k+list(p)
@lru_cache(None)
def i_(k): return [1] if k<=0 else pa(i_(k-1),sh(i_(k-2),1))
@lru_cache(None)
def v_(k): return [1] if k<=0 else ([1,1] if k==1 else pa(sh(v_(k-1),1),sh(v_(k-2),1)))
@lru_cache(None)
def p_(k): return [1] if k<=0 else pa(sh(q_(k-1),1),p_(k-2))
@lru_cache(None)
def q_(k): return [1] if k==0 else ([1,1] if k==1 else pa(p_(k-1),sh(q_(k-2),2)))
def prod(f,L,s=0):
    r=[1]
    for l in L: r=pm(r,f(l-s))
    return r
def IKV(L):
    l=len(L)
    I=pa(prod(i_,L),sh(prod(i_,L,1),1))
    K=pa(prod(p_,L),sh(prod(q_,L,1),l+1),sh(prod(q_,L),1),prod(p_,L,1))
    V=pa(sh(prod(v_,L),1),sh(prod(v_,L,1),l))
    return I,K,V
def get(p,k): return p[k] if k<len(p) else 0
N=int(sys.argv[1])
from collections import Counter
st=Counter()
for n in range(4,N+1):
    g=defaultdict(list)
    for L in parts(n-1):
        if len(L)<3: continue
        _,l,A,B,N4,E=data(L)
        I,K,V=IKV(L);W=pa(I,K,V)
        if n<=16:
            # W from types: sum over 4 cross pairs, plus trivial pairs (S or U empty/full)
            R=[0]*(n+1)
            for t,c in E.items():
                for i in range(4):
                    for j in range(i): R[t[i]+t[j]]+=c
                R[A]-=c;R[B]-=c
            tr=[0]*(n+1)
            def ad(s,u,c):
                for e in (s+u,B-s+u,s+A-u,n-s-u): tr[e]+=c
            for u in range(A+1): ad(0,u,comb(A,u))
            for s in range(1,B+1): ad(s,0,comb(B,s))
            assert [x+y for x,y in zip(R,tr)]==W+[0]*(n+1-len(W)),L
            if A>=3: assert R[2]==A*B-(n-1)+l
        g[l,min(A,B)].append((L,A,I,K,V,W))
    for (l,_),X in g.items():
        for i in range(len(X)):
            for j in range(len(X)):
                if i==j: continue
                (L,A,I,K,V,W),(L2,A2,I2,K2,V2,W2)=X[i],X[j]
                a=1
                while L.count(a)==L2.count(a): a+=1
                d=L.count(a)-L2.count(a); d1=L.count(a+1)-L2.count(a+1)
                r1=L.count(1)
                if a==1: continue
                D=[get(W,k)-get(W2,k) for k in range(n+1)]
                DK=[get(K,k)-get(K2,k) for k in range(n+1)]
                DI=[get(I,k)-get(I2,k) for k in range(n+1)]
                DV=[get(V,k)-get(V2,k) for k in range(n+1)]
                if A!=A2:
                    if sum(x%2 for x in L)==0:
                        f=next(k for k in range(n+1) if D[k]); st['flip',f,D[f],l]+=1
                    continue
                if d<0: continue
                assert not any(DI[:a+3]) and DI[a+3]==(-1)**(a+1)*(l-2)*d
                if a%2==0:
                    assert not any(DK[:a+2]) and DK[a+2]==-d; k=a+2
                    assert DV[k]<=0
                elif r1:
                    assert not any(DK[:a+2]) and DK[a+2]==r1*d; k=a+2
                    assert DV[k]>=0
                else:
                    assert not any(DK[:a+3]) and DK[a+3]==(l-2)*d-d1 ; k=a+3
                    assert 2*(l-2)*d-d1>0 and DV[k]>=0
                assert D[k]!=0
                if DV[k]: st['V',a%2,bool(r1),DV[k],D[k]]+=1
                st['ok',a%2,bool(r1)]+=1
for k,v in sorted(st.items(),key=str): print(k,v)
