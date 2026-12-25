# Verifies the case analysis of the proof for all coprime 2<=a<b<=N.
import sys
from math import gcd
from families import FAM, famdata, nonrep, witness_check
def rule(a,b):
    """returns (m,u,v) from the general families, or None if (a,b) is in the finite list"""
    if a==2: return (2,b-1,0)
    if a<=14:
        m,v,ps,c,L=famdata(a)
        if b>=L: return (m,(c*b)%L,v)
        return None
    if b>=25: return (5,(24*b)%30,(2*a)%30)
    return None
def search(a,b):
    f=a*b-a-b
    for m in range(1,8):
        for u in range(b):
            for v in range(a):
                n=(m-1)*a*b+a*u+b*v
                if n<4*f: continue
                if witness_check(a,b,m,u,v): return (m,u,v)

N=int(sys.argv[1]); BR=int(sys.argv[2])
finite={}
for a in range(2,N):
    for b in range(a+1,N):
        if gcd(a,b)!=1: continue
        w=rule(a,b); general = w is not None
        if w is None:
            w=search(a,b); finite[(a,b)]=w
            assert w is not None,(a,b)
        m,u,v=w
        n=witness_check(a,b,m,u,v); assert n is not None,(a,b,w)
        assert n>=4*(a*b-a-b),(a,b,w)
        if a<BR and b<BR: assert nonrep(a,b,n),(a,b,w)
print("ok; finite cases:",len(finite))
import json
json.dump({f"{a},{b}":w for (a,b),w in finite.items()},open("finite_witnesses.json","w"))
