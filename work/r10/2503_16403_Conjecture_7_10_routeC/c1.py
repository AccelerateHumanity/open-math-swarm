# c1 of Omega(Q;t) by exact chain counting: Omega(t)=#multichains; interpolate
import sys
from fractions import Fraction as F
from functools import lru_cache
from math import factorial
@lru_cache(None)
def lin(lam,mu):
    # number of cells n; Omega(t) for t=0..n via DP over strict partitions between mu and lam
    l=len(lam); mu=mu+(0,)*(l-len(mu)); n=sum(lam)-sum(mu)
    states=[]
    def gen(i,cur):
        if i==l: states.append(tuple(cur)); return
        for v in range(mu[i],lam[i]+1):
            if i and not (cur[-1]>v or cur[-1]==v==0): continue
            gen(i+1,cur+[v])
    gen(0,[])
    states.sort(key=sum)
    # logZ[mu->x]: use strict chain counts: s_k(x); c1=sum (-1)^(k-1)/k s_k(lam)
    N=len(states)
    below=[[j for j in range(i) if all(a<=b for a,b in zip(states[j],states[i]))] for i in range(N)]
    s=[0]*N; s[0]=1; tot=F(0)
    k=0
    while any(s):
        k+=1
        s=[sum(s[j] for j in below[i]) for i in range(N)]
        tot+=F((-1)**(k-1),k)*s[-1]
    return tot
def connected(lam,mu):
    l=len(lam); mu=mu+(0,)*(l-len(mu))
    cells={(i,j) for i in range(l) for j in range(i+mu[i],i+lam[i])}
    st=[next(iter(cells))]; seen=set(st)
    while st:
        a,b=st.pop()
        for c in((a+1,b),(a-1,b),(a,b+1),(a,b-1)):
            if c in cells and c not in seen: seen.add(c); st.append(c)
    return len(seen)==len(cells)
def stricts(m,l):
    if l==0: yield (); return
    for a in range(l,m+1):
        for r in stricts(a-1,l-1): yield (a,)+r
if __name__=="__main__":
    for l in range(1,5):
        for lam in stricts(6 if l<4 else 6,l):
            for m in range(0,l-1):
                for mu in stricts(6,m):
                    if any(a>b for a,b in zip(mu,lam)): continue
                    if not connected(lam,mu): continue
                    if any(mu[i]==lam[i] for i in range(m)): continue
                    c=lin(lam,mu); print("l",l,"d",l-m,lam,mu,c)
