# random search for violations of ultra-log-concavity of support enumerators of integral polymatroids (2611.35499 Conj 1.2)
import random,sys,itertools
from math import comb
from fractions import Fraction as F
random.seed(int(sys.argv[1])); import time; T=time.time()+float(sys.argv[2])
def counts(n,f):
    # DFS lattice points
    c=[0]*(n+1); N=1<<n
    def go(i,s,k):
        # s: dict of sums for subsets of first i, list
        if i==n: c[k]+=1; return
        m=min(f[S|1<<i]-s[S] for S in range(1<<i))
        for x in range(m+1): go(i+1,s+[t+x for t in s],k+(x>0))
    go(0,[0],0); return c
def rnd(n):
    # sum of simple submodular functions: truncations min(sum a_i, r), then global monotone closure ops; also random greedy tightening
    N=1<<n; f=[0]*N
    for _ in range(random.randint(1,3)):
        t=random.random(); A=[random.choice([0,1,1,2,3,5]) for _ in range(n)]
        r=random.randint(1,max(1,sum(A)))
        for S in range(1,N): f[S]+=min(r,sum(A[i] for i in range(n) if S>>i&1))
    # random local decreases preserving submodularity+monotone
    for _ in range(random.randint(0,3*N)):
        S=random.randrange(1,N); f[S]+=random.choice([-1,-1,1])
        ok=f[S]>=0
        for i in range(n):
            if not ok: break
            b=1<<i
            if S&b: ok&=f[S]>=f[S^b]
            else: ok&=f[S]<=f[S|b]
        if ok:
          for U in {S}|{S^(1<<i) for i in range(n)}|{S^(1<<i)^(1<<j) for i in range(n) for j in range(i)}:
            for i in range(n):
                for j in range(i):
                    a,b=1<<i,1<<j
                    if U&a or U&b: continue
                    if f[U|a]+f[U|b]<f[U]+f[U|a|b]: ok=False
        if not ok: f[S]=f0
        f0=None
    return f
def rnd2(n):
    N=1<<n; f=None
    base=rnd0(n)
    f=base
    for _ in range(random.randint(0,4*N)):
        S=random.randrange(1,N); old=f[S]; f[S]+=random.choice([-1,-1,1]); ok=f[S]>=0
        for i in range(n):
            b=1<<i
            ok=ok and (f[S]>=f[S^b] if S&b else f[S]<=f[S|b])
        if ok:
          for U in {S}|{S^(1<<i) for i in range(n)}|{S^(1<<i)^(1<<j) for i in range(n) for j in range(i)}:
            for i in range(n):
              for j in range(i):
                a,b=1<<i,1<<j
                if not(U&a or U&b) and f[U|a]+f[U|b]<f[U]+f[U|a|b]: ok=False
        if not ok: f[S]=old
    return f
def rnd0(n):
    N=1<<n; f=[0]*N
    for _ in range(random.randint(1,3)):
        A=[random.choice([0,1,1,2,3,4]) for _ in range(n)]; r=random.randint(1,max(1,sum(A)))
        for S in range(1,N): f[S]+=min(r,sum(A[i] for i in range(n) if S>>i&1))
    return f
best={}; tot=0
while time.time()<T:
    n=random.choice([3,3,4,4,5]); f=rnd2(n)
    if n==5 and f[-1]>8 or n==4 and f[-1]>14: continue
    c=counts(n,f); tot+=1
    for k in range(1,n):
        if c[k+1]*c[k-1]==0: continue
        q=F(c[k]*c[k]*comb(n,k+1)*comb(n,k-1),comb(n,k)**2*c[k+1]*c[k-1])
        if (n,k) not in best or q<best[n,k][0]: best[n,k]=(q,c,f)
for k in sorted(best): print(k,float(best[k][0]),best[k][1:])
print(tot)
