"""Regular nilpotent T (single Jordan block, size 3m): Y_j = 1 for all |j|=3m.
Compute sigma by brute force and compare with the bare sum (prefactor 1)."""
import sys
from fractions import Fraction
from check import data, bare_sum, subspaces, apply, rank, g
from math import comb
def bare_nil(m,q):
    Y={(a,b,3*m-a-b):1 for a in range(3*m+1) for b in range(3*m+1-a)}
    return bare_sum(Y,q)
def sigma_nil(m,p):
    n=3*m; T=[[1 if c==r+1 else 0 for c in range(n)] for r in range(n)]
    s=0
    for W in subspaces(n,m,p):
        TW=[apply(T,v,p) for v in W]; T2W=[apply(T,v,p) for v in TW]
        if rank(list(W)+TW+T2W,p)==n: s+=1
    return s
for (m,p) in [(1,5),(2,3),(3,2)]:
    s=sigma_nil(m,p); a,b=bare_nil(m,p)
    print(m,p,"sigma",s,"bare",a,b,"ratio",Fraction(s)/a, "q^{m(m+1)/2}=",p**(m*(m+1)//2),flush=True)
