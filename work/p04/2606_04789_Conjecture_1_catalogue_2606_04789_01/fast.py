# Same polynomial, represented as sum_{(e,j)} a_{e,j} x^e (1+x)^j (exact integers).
import sys
from sympy import totient, divisors
from math import comb
sys.setrecursionlimit(100000)
def mul(A,B):
    r={}
    for (e1,j1),a in A.items():
        for (e2,j2),b in B.items():
            k=(e1+e2,j1+j2); r[k]=r.get(k,0)+a*b
    return {k:v for k,v in r.items() if v}
def add(A,B):
    r=dict(A)
    for k,v in B.items(): r[k]=r.get(k,0)+v
    return {k:v for k,v in r.items() if v}
def rep(n):
    ds=[d for d in divisors(n) if 1<d<n]; m=len(ds)
    w=[int(totient(n//d)) for d in ds]
    cl=[(d*d)%n==0 for d in ds]
    adj=[0]*m
    for i in range(m):
        for j in range(m):
            if i!=j and (ds[i]*ds[j])%n==0: adj[i]|=1<<j
    loc=[{(1,0):w[i]} if cl[i] else {(0,w[i]):1,(0,0):-1} for i in range(m)]
    memo={}
    def f(mask):
        if mask==0: return {(0,0):1}
        if mask in memo: return memo[mask]
        best=-1;bd=-1;mm=mask
        while mm:
            v=(mm&-mm).bit_length()-1; mm&=mm-1
            dg=bin(adj[v]&mask).count('1')
            if dg>bd: bd=dg;best=v
        v=best
        if bd==0:
            r={(0,0):1}; mm=mask
            while mm:
                u=(mm&-mm).bit_length()-1; mm&=mm-1
                r=mul(r,add({(0,0):1},loc[u]))
        else:
            r=add(f(mask&~(1<<v)), mul(loc[v], f(mask&~(1<<v)&~adj[v])))
        memo[mask]=r; return r
    return f((1<<m)-1), len(memo)
def coeffs(R):
    D=max(e+j for (e,j) in R)
    s=[0]*(D+1)
    for (e,j),a in R.items():
        c=1
        for r in range(j+1):
            s[r+e]+=a*c
            c=c*(j-r)//(r+1)
    while len(s)>1 and s[-1]==0: s.pop()
    return s
def check(p):
    lc=all(p[k]*p[k]>=p[k-1]*p[k+1] for k in range(1,len(p)-1))
    i=0
    while i+1<len(p) and p[i+1]>=p[i]: i+=1
    while i+1<len(p) and p[i+1]<=p[i]: i+=1
    return lc, i==len(p)-1, all(x>0 for x in p)
if __name__=="__main__":
    if sys.argv[1]=="test":
        from compute import indep_poly
        for n in range(2,400): assert coeffs(rep(n)[0])==indep_poly(n),n
        print("agree"); sys.exit()
    for a in sys.argv[1:]:
        n=int(a); R,st=rep(n); s=coeffs(R)
        print(n,"states",st,"terms",len(R),"alpha",len(s)-1,"lc,unimodal,positive",check(s),flush=True)
