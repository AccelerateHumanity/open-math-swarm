"""LR products by Schur multiplication."""
from collections import Counter
from functools import lru_cache
@lru_cache(None)
def hstrip(lam,k):
    out=[]
    def rec(i,rem,cur):
        if i==len(lam):
            last=lam[-1] if lam else 10**9
            if rem<=last: out.append(tuple(cur)+((rem,) if rem else ()))
            return
        mx=rem if i==0 else min(rem,lam[i-1]-lam[i])
        for a in range(mx+1): rec(i+1,rem-a,cur+[lam[i]+a])
    rec(0,k,[]); return out
def mulh(v,k):
    r=Counter()
    for l,c in v.items():
        for m in hstrip(l,k): r[m]+=c
    return r
def mulschur(vec,nu):
    """vec * s_nu, Jacobi-Trudi"""
    L=len(nu); tot=Counter()
    def rec(i,used,sg,v):
        if i==L:
            for a,b in v.items(): tot[a]+=sg*b
            return
        for j in range(L):
            if j in used: continue
            k=nu[i]-i+j
            if k<0: continue
            s=sg*(-1)**sum(1 for u in used if u>j)
            rec(i+1,used|{j},s,mulh(v,k) if k else v)
    rec(0,frozenset(),1,vec)
    return Counter({a:b for a,b in tot.items() if b})
