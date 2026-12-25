# Test Question 4.9 (Miyamoto 2609.33703): non-cyclotomic irreducible factors f of S_{r/s} have f(1)>=2 ?
# and Conjecture 1.2 sanity for small primes.
import sys
from math import gcd
from flint import fmpz_poly
q = fmpz_poly([0,1]); one = fmpz_poly([1])
def hj(r,s):
    cs=[]
    while s:
        c=-((-r)//s)  # ceil
        cs.append(c); r,s = s, c*s-r
    return cs
def S_poly(r,s):
    r = r % s
    if r==0: r=s  # only s=1
    r += s  # r/s>1
    cs=hj(r,s)
    # M = prod R^c S' ; R=[[q,1],[0,1]], S'=[[0,-1],[q,0]]
    a,b,c,d = one,fmpz_poly(0),fmpz_poly(0),one
    for ci in cs:
        for _ in range(ci):
            a,b,c,d = a*q, a+b, c*q, c+d
        a,b,c,d = b*q, -a, d*q, -c
    C=c
    # strip q powers
    coeffs=C.coeffs()
    k=0
    while coeffs[k]==0: k+=1
    C=fmpz_poly(coeffs[k:])
    if C(1)<0: C=-C
    return C
def is_cyclo(f):
    return f.is_cyclotomic() if hasattr(f,'is_cyclotomic') else False
N=int(sys.argv[1])
bad=0
for s in range(2,N+1):
    for r in range(1,s):
        if gcd(r,s)!=1: continue
        P=S_poly(r,s)
        assert P(1)==s, (r,s,P)
        c,facs=P.factor()
        for f,e in facs:
            if f.degree()>0 and f.is_cyclotomic()==0 and abs(f(1))<2:
                print("COUNTEREX", r, s, f, P); bad+=1
print("done",N,"bad",bad)
