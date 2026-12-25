"""Sanity checks for the write-up (not part of the proof).
F(n,m) = sum_k S(n,k) m(m-2)...(m-2k+2) is compared with direct counts for the involution cover,
with Theorem 3 of the paper, and with hill climbing over covers of K_4 and K_5 for small m."""
import itertools, random
import numpy as np
def S(n,k): return 1 if n==k==0 else 0 if n==0 or k==0 else k*S(n-1,k)+S(n-1,k-1)
def F(n,m):
    t=0
    for k in range(1,n+1):
        p=S(n,k)
        for i in range(k): p*=m-2*i
        t+=p
    return t
def count(n,m,s):
    ok=np.ones((m,)*n,bool)
    for (i,j),p in s.items():
        M=np.ones((m,m),bool); M[np.arange(m),p]=False
        ok&=M.reshape([m if a in(i,j) else 1 for a in range(n)])
    return int(ok.sum())
for m in range(2,40):
    assert F(4,m)==m**4-6*m**3+15*m*m-13*m
for n in (4,5,6):
    for m in (2,4,6):
        t=[x^1 for x in range(m)]
        assert count(n,m,{e:t for e in itertools.combinations(range(n),2)})==F(n,m)
print("formula checks ok")
random.seed(1)
def climb(n,m,runs,steps):
    E=list(itertools.combinations(range(n),2)); best=0
    for _ in range(runs):
        if _%2: s={e:random.sample(range(m),m) for e in E}
        else:
            t=[x^1 if x<m-m%2 else x for x in range(m)]; s={e:t[:] for e in E}
        c=count(n,m,s); best=max(best,c)
        for _ in range(steps):
            e=random.choice(E); a,b=random.sample(range(m),2)
            s[e][a],s[e][b]=s[e][b],s[e][a]
            d=count(n,m,s)
            if d>=c or random.random()<0.02: c=d; best=max(best,c)
            else: s[e][a],s[e][b]=s[e][b],s[e][a]
    return best
for n,m in [(4,3),(4,4),(4,5),(4,7),(5,3),(5,4),(5,5),(5,6),(5,7)]:
    print(n,m,"best found",climb(n,m,12,1500),"F",F(n,m),flush=True)
