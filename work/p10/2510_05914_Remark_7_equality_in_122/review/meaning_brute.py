"""Literal transcription of the Lean definitions (integer indices, zero outside, burnProb,
product over j in range(n+2), burntCount), full enumeration of statuses, exact arithmetic."""
from fractions import Fraction as F
from itertools import product
def burn(a,b,g,l,d): return {(0,0):F(0),(1,0):a,(0,1):b,(1,1):g}[l,d]
def run(a,b,N):
    r=(1-a)*(1-b)/(a*b); law={(1,):F(1)}; out=[]
    for n in range(N+1):
        assert sum(law.values())==1
        p=sum(w for v,w in law.items() if sum(v)==0); assert p<=r; out.append(p)
        EY=sum(w*sum(v) for v,w in law.items())
        new={}
        for v,w in law.items():
            X=lambda j: v[j] if 0<=j<=n else 0
            for e in product((0,1),repeat=n+2):
                q=w
                for j in range(n+2):
                    pr=burn(a,b,F(1),X(j-1),X(j)); q*= pr if e[j] else 1-pr
                    if q==0: break
                if q: new[e]=new.get(e,0)+q
        if n==2: print("  E[Y_2]=",EY,"vs printed (134)",1+2*(a+b-1))
        law=new
    print(a,b,"r=",float(r),"P(Y_n=0):",[round(float(x),6) for x in out])
for a,b in [(F(9,10),F(4,5)),(F(3,5),F(3,5)),(F(9,10),F(1,5)),(F(1),F(1,3)),(F(1,3),F(1)),(F(1),F(1))]: run(a,b,9)
