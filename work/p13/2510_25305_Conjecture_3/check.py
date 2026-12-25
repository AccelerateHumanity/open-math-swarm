"""Exact check of the tail inequality P(T_H<=k) <= surj(k,m)/m^k and of E[T_H] >= m H_m, m=floor(n/l),
for all regular l-uniform hypergraphs on [n] (small n; random sample when there are too many families)."""
from fractions import Fraction as Fr
from itertools import combinations
import random
def surj_table(m,K):
    w=[[0]*(m+1) for _ in range(K+1)]; w[0][0]=1
    for k in range(K):
        for s in range(m+1): w[k+1][s]=(s*w[k][s-1] if s else 0)+(m-s)*w[k][s]
    return [w[k][m] for k in range(K+1)]
def analyse(n,F,m,K=12):
    N=len(F); full=(1<<n)-1
    d={0:1}; cov=[]
    for k in range(K+1):
        cov.append(d.get(full,0)); e={}
        for S,c in d.items():
            for f in F: e[S|f]=e.get(S|f,0)+c
        d=e
    memo={full:Fr(0)}
    def E(S):
        if S not in memo:
            stay=sum(1 for f in F if S|f==S)
            memo[S]=(N+sum(E(S|f) for f in F if S|f!=S))/Fr(N-stay)
        return memo[S]
    return cov,E(0)
random.seed(1); tot=0
for n in range(1,8):
    for l in range(1,n+1):
        ed=[sum(1<<i for i in c) for c in combinations(range(n),l)]; m=n//l; w=surj_table(m,12)
        best=None; cnt=0; it=range(1,1<<len(ed)) if len(ed)<=15 else None
        def fams():
            if it: 
                for b in it: yield [ed[i] for i in range(len(ed)) if b>>i&1]
            else:
                for _ in range(20000): yield random.sample(ed,random.choice([x for x in range(1,min(len(ed),15)+1) if x*l%n==0] or [len(ed)]))
        for F in fams():
            if len(F)*l%n: continue
            if len({sum(f>>i&1 for f in F) for i in range(n)})>1: continue
            cov,e=analyse(n,F,m); cnt+=1
            assert all(cov[k]*m**k<=w[k]*len(F)**k for k in range(13)),(n,F)
            best=e if best is None else min(best,e)
        lb=m*sum(Fr(1,j) for j in range(1,m+1)); tot+=cnt
        if best is not None: assert best>=lb; print(n,l,"regular families:",cnt,"min E:",best,"bound:",lb)
print("all passed",tot)
