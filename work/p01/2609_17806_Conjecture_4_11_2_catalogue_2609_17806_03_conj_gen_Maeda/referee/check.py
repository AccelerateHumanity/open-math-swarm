# independent check: a_2 conjugates = 2 Re(gamma_j), gamma_j^n = eps(beta) beta; poly should be in Z[X], irreducible, degree n
import mpmath as mp, sympy as sp
from math import isqrt
mp.mp.dps=400
def order(q):
    k=1
    while True:
        M=2**(k+2)
        for y in range(1,isqrt(M//q)+1):
            r=M-q*y*y; x=isqrt(r)
            if x*x==r and x%2==1 and y%2==1: return k,x,y
        k+=1
X=sp.Symbol('X')
for q in [23,31,47,71,79,103,127,151,167,191,199,223,239,263,271,311,383,431,439,479]:
    n,x,y=order(q)
    eps=sp.legendre_symbol(x*pow(2,-1,q)%q,q)
    beta=mp.mpc(x,y*mp.sqrt(q))/2*eps
    r=mp.root(beta,n)
    vals=[2*mp.re(r*mp.expj(2*mp.pi*j/n)) for j in range(n)]
    c=mp.polyroots if False else None
    poly=[mp.mpf(1)]
    for v in vals:
        poly=[a-(v*b) for a,b in zip(poly+[0],[0]+poly)]
    ints=[int(mp.nint(a)) for a in poly]; err=max(abs(a-b) for a,b in zip(poly,ints))
    P=sp.Poly(ints,X)
    h=sp.ntheory.factor_  # dummy
    print(q,n,float(err)<1e-50,P.is_irreducible, (q+1)<=2**(n+2))
