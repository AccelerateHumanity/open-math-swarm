# linear coefficient of Omega for shifted skew shapes lam/mu inside staircase n: c1 = log(zeta)
import sys, itertools
from fractions import Fraction as F
from functools import lru_cache
n=int(sys.argv[1])
S=[]
for r in range(n+1):
    for c in itertools.combinations(range(n,0,-1),r): S.append(c)
S.sort(key=lambda c:(sum(c),c))
def leq(a,b): return len(a)<=len(b) and all(x<=y for x,y in zip(a,b))
idx={s:i for i,s in enumerate(S)}
up=[[j for j in range(len(S)) if j!=i and leq(S[i],S[j])] for i in range(len(S))]
def c1from(m):
    v={idx[m]:1}; res={}; k=1
    while v:
        w={}
        for i,x in v.items():
            for j in up[i]: w[j]=w.get(j,0)+x
        for j,x in w.items(): res[j]=res.get(j,0)+F((-1)**(k-1)*x,k)
        v=w;k+=1
    return {S[j]:x for j,x in res.items()}
if __name__=="__main__":
    for m in S:
        for l,x in c1from(m).items():
            if x!=0 and len(l)-len(m)>=2 and l[0]==n:
                print(l,m,sum(l)-sum(m),x)
