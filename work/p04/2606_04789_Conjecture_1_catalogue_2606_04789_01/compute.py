# Independence polynomial of Gamma(Z_n) via divisor-class quotient.
# Class V_d = {x in [1,n-1]: gcd(x,n)=d}, d|n, 1<d<n, size phi(n/d).
# V_d clique iff n | d^2, else independent; V_d--V_e complete iff n | d*e.
import sys
from math import gcd
from functools import lru_cache
from sympy import totient, divisors
from math import comb

def polymul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):
                r[i+j]+=x*y
    return r
def polyadd(a,b):
    if len(a)<len(b): a,b=b,a
    r=list(a)
    for i,y in enumerate(b): r[i]+=y
    return r

def indep_poly(n):
    ds=[d for d in divisors(n) if 1<d<n]
    m=len(ds)
    w=[int(totient(n//d)) for d in ds]
    cl=[(d*d)%n==0 for d in ds]
    adj=[0]*m
    for i in range(m):
        for j in range(m):
            if i!=j and (ds[i]*ds[j])%n==0: adj[i]|=1<<j
    # local polynomial for nonempty choice from class
    loc=[]
    for i in range(m):
        if cl[i]: loc.append([0,w[i]])
        else: loc.append([0]+[comb(w[i],k) for k in range(1,w[i]+1)])
    memo={}
    def f(mask):
        if mask==0: return [1]
        if mask in memo: return memo[mask]
        # choose vertex of max degree within mask
        best=-1;bd=-1;mm=mask
        while mm:
            v=(mm&-mm).bit_length()-1; mm&=mm-1
            dg=bin(adj[v]&mask).count('1')
            if dg>bd: bd=dg;best=v
        v=best
        if bd==0:
            r=[1]; mm=mask
            while mm:
                u=(mm&-mm).bit_length()-1; mm&=mm-1
                r=polymul(r,polyadd([1],loc[u]))
            memo[mask]=r; return r
        r=polyadd(f(mask&~(1<<v)), polymul(loc[v], f(mask&~(1<<v)&~adj[v])))
        memo[mask]=r; return r
    p=f((1<<m)-1)
    while len(p)>1 and p[-1]==0: p.pop()
    return p

def check(p):
    lc=all(p[k]*p[k]>=p[k-1]*p[k+1] for k in range(1,len(p)-1))
    # unimodal
    i=0
    while i+1<len(p) and p[i+1]>=p[i]: i+=1
    while i+1<len(p) and p[i+1]<=p[i]: i+=1
    return lc, i==len(p)-1

if __name__=="__main__":
    a,b=int(sys.argv[1]),int(sys.argv[2])
    for n in range(a,b):
        p=indep_poly(n)
        assert sum(p)>=1
        lc,um=check(p)
        if not (lc and um): print("FAIL",n,lc,um,flush=True)
    print("done",a,b)
