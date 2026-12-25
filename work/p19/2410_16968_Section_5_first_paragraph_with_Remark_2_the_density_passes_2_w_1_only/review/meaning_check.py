"""Independent check of the Lean definitions (marked/Selects/expectedDensity/density/DR) and Table 1/2 of
arXiv:2410.16968.  Exact arithmetic.  Part 1 transcribes the Lean definitions literally: for every order rho,
sums the number of marked positions over all words of length n, for n = N and N+1; per-word expected counts grow
linearly in n (each new letter adds the gamechanger probability), so the difference is the density."""
from fractions import Fraction as F
from itertools import product, permutations
from math import factorial, log2, log10
def counts(s,k,w,n,rho):
    tot=0
    for x in product(range(s),repeat=n):
        r=[rho[x[i:i+k]] for i in range(n-k+1)]; M=set()
        for j in range(n-(w+k-1)+1):
            M.add(min(range(j,j+w),key=lambda l:(r[l],l)))
        tot+=len(M)
    return F(tot,s**n)
def DRlean(s,k,w):
    words=list(product(range(s),repeat=k)); tot=F(0); N=w+k
    for p in permutations(range(len(words))):
        rho=dict(zip(words,p)); c=[counts(s,k,w,N+i,rho) for i in range(3)]
        assert c[1]-c[0]==c[2]-c[1]
        tot+=c[1]-c[0]
    return tot/factorial(len(words))
def prim(s,n):
    P=[0]*(n+1)
    for i in range(1,n+1): P[i]=s**i-sum(P[d] for d in range(1,i) if i%d==0)
    return P
def DRformula4(s,k,w):   # formula (4) as printed in the paper
    P=prim(s,w); d=F(0)
    for t in range(1,w+1):
        d+=F(1,t)*(P[t]+sum(P[p]*s**(t-p)*(2*t-2*p+1-F(4*t-4*p-1,s)+F(2*t-2*p-2,s*s)) for p in range(1,t)))
    d-=F(2,w+1)*sum(P[p]*s**(w-p)*(w-p+1-F(w-p,s)) for p in range(1,w+1))
    return F(2,w+1)+d/s**(w+k)
for s,k,w in [(2,2,1),(2,2,2),(3,1,1),(4,1,1)]:
    a,b=DRlean(s,k,w),DRformula4(s,k,w); print(s,k,w,a,b); assert a==b
for s,W,lg in [(2,17,log2),(10,30,log10)]:
    for w in (2,3,4,5,W-2,W-1,W,W+1):
        k=max(w,5); e=(w+1)*DRformula4(s,k,w)-2
        print("sigma",s,"k",k,"w",w,"sign",">" if e>0 else "<",round(lg(abs(e)),1))
for s in range(2,31):
    W={2:17,3:17,4:19}.get(s,2*s+10)
    assert all((DRformula4(s,w,w)>F(2,w+1)) if w<W else (DRformula4(s,w,w)<F(2,w+1)) for w in range(2,W+12)),s
    assert DRformula4(s,1,1)==1
print("threshold ok for sigma=2..30")
