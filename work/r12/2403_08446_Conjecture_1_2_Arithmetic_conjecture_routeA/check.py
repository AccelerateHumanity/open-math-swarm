"""Exact check of  r*2S'(1) = 1 - r^2 (mod s)  and of the collision criterion, all s <= N."""
import sys
from math import gcd
def add(a,b,k=1):
    n=max(len(a),len(b)); c=[0]*n
    for i,x in enumerate(a): c[i]+=x
    for i,x in enumerate(b): c[i]+=k*x
    while c and c[-1]==0: c.pop()
    return c
def mul(a,b):
    if not a or not b: return []
    c=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return c
def cf(r,s):
    L=[]
    while s: c=-(-r//s); L.append(c); r,s=s,c*s-r
    return L
def RS(L):
    x,y=[1],[]
    for c in reversed(L): x,y=add(mul([1]*c,x),[0]*(c-1)+y,-1),x
    return x,y
N=int(sys.argv[1]); coll=0; ex=[]
for s in range(2,N+1):
    seen={}
    for r in range(1,s):
        if gcd(r,s)>1: continue
        S=RS(cf(r+s,s))[1]
        assert sum(S)==s and S==RS(cf(r,s))[1]
        D=2*sum(i*x for i,x in enumerate(S))
        assert (r*D-1+r*r)%s==0,(r,s)
        seen.setdefault(tuple(S),[]).append(r)
    for S,l in seen.items():
        for i,a in enumerate(l):
            assert pow(-a,-1,s) in l
            for b in l[:i]:
                assert (a-b)*(a*b+1)%s==0
                if (a*b+1)%s: coll+=1; ex.append((s,b,a))
print("ok up to",N,"extra collisions",coll,ex[:12])
