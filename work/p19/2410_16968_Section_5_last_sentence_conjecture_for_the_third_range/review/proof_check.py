"""Independent check of the proof steps (reviewer PROOF). Exact arithmetic except part C."""
from fractions import Fraction as F
from itertools import product, permutations
import random
def kms(u,k,cnt,a=0): return [u[a+i:a+i+k] for i in range(cnt)]
def tf(x): return len(set(x)), int(x[-1] not in x[:-1])
# A: straight from the definition: mark leftmost minima in windows, compare with (1+m p)/n, and DR with E[(1+f)/t]
def partA(s,k,w,ns,orders=None):
    words=list(product(range(s),repeat=k)); n_o=0; tot=F(0)
    for perm in (orders or permutations(range(len(words)))):
        r=dict(zip(words,perm)); n_o+=1
        def game(v):
            x=[r[y] for y in kms(v,k,w+1)]
            return min(x)==x[0] or all(x[-1]<y for y in x[:-1])
        p=F(sum(game(v) for v in product(range(s),repeat=w+k)),s**(w+k)); tot+=p
        for n in ns:
            m=n+1-w-k; c=0
            for v in product(range(s),repeat=n):
                x=[r[y] for y in kms(v,k,n-k+1)]
                c+=len({min(range(a,a+w),key=lambda i:(x[i],i)) for a in range(m+1)})
            assert F(c,n*s**n)==(1+m*p)/n
    if orders is None:
        d=sum(F(1+f,t) for t,f in (tf(kms(v,k,w+1)) for v in product(range(s),repeat=w+k)))/s**(w+k)
        assert d==tot/n_o; print("A ok",s,k,w,"DR =",d)
for w in (1,2,3,4,5): partA(2,2,w,(w+1,w+2,w+3,w+4))
rng=random.Random(1)
for w in (2,4): partA(2,3,w,(w+3,w+6),[rng.sample(range(8),8) for _ in range(15)])
for w in (2,3): partA(3,2,w,(w+3,),[rng.sample(range(9),9) for _ in range(15)])
print("A (sampled orders, k=3 and sigma=3) ok")
# B: every inequality of the proof, exactly
for s,k,W in ((2,1,9),(2,2,11),(2,3,11),(2,4,9),(3,1,6),(3,2,7),(4,2,5)):
    N=s**k; ei={};ef={};dr={};efd={}
    for w in range(0,W+1):
        e1=e2=e3=F(0); T=s**(w+k); pairs={}
        cnt={}
        for v in product(range(s),repeat=w+k):
            x=kms(v,k,w+1); c=tf(x); cnt[c]=cnt.get(c,0)+1
            if w<=6:
                for i in range(w+1):
                    for j in range(i): pairs[j,i]=pairs.get((j,i),0)+(x[i]==x[j])
        assert all(q*N==T for q in pairs.values())
        ei[w]=sum(F(c,t) for (t,f),c in cnt.items())/T
        ef[w]=F(sum(c*f for (t,f),c in cnt.items()),T)
        efd[w]=sum(F(c*f,t) for (t,f),c in cnt.items())/T
        dr[w]=ei[w]+efd[w]
        assert ei[w]<=F(1,w+1)+F(1,N) and ef[w]<=F(N,w+1)
        assert dr[w]>=F(1,N) and dr[w]>=(2-F(w,N))/(w+1) and dr[w]<=F(2,w+1)+F(2,N)
        for a in range(0,w-k+1):
            b=w-k-a
            assert efd[w]<=ei[a]*ef[b]<=(F(1,a+1)+F(1,N))*F(N,b+1)
            assert N*dr[w]<=1+F(N,w+1)+(1+F(N,a+1))*F(N,b+1)
    assert all(dr[w+1]<=dr[w] for w in range(1,W))
    print("B ok",s,k,"w<=",W)
# C: Monte Carlo of N*DR at w=2KN+k, compared with 1+3/K
for s,k,K,R in ((2,8,1,2000),(2,8,2,1000),(2,8,4,500),(2,12,1,200),(3,6,1,500),(4,5,1,500)):
    N=s**k; w=2*K*N+k; S=0
    for _ in range(R):
        x=0; seen=set(); 
        for i in range(w+k):
            x=(x*s+int(rng.random()*s))%N
            if i==w+k-1: f=x not in seen
            if i>=k-1: seen.add(x)
        S+=(1+f)/len(seen)
    print(f"C sigma={s} k={k} K={K} w/N={w/N:.3f} N*DR~{N*S/R:.4f} bound {1+3/K:.3f}")
