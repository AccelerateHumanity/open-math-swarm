"""Independent recheck, exact integer arithmetic, alpha=(p+sqrt(D))/q, q>0.
A: f_phi(n)=1 for n<=N.  B: first n with f!=1 for many alpha.
C: f(n)=1 iff 0<alpha*x_n-y_n<=1, tested at high precision.
D: quantitative form: whenever delta={alpha m} with 4delta<min(1,alpha-1,2-alpha),
   either |alpha^2-alpha-Z|<=5delta or one of the n's used in the proof violates f(n)=1."""
from math import isqrt
from fractions import Fraction as F
from decimal import Decimal as Dc, getcontext, ROUND_FLOOR
import random
getcontext().prec=80
def fl(a,b,D,q):           # floor((a+b sqrt D)/q), q>0, D nonsquare
    s=isqrt(b*b*D); s = s if b>=0 else -s-1
    return (a+s)//q
def f(p,D,q,n):
    a=fl(p*n,n,D,q)
    return fl((p*p+D)*n,2*p*n,D,q*q)-fl(p*a,a,D,q)
N=10**6
assert all(f(1,5,2,n)==1 for n in range(1,N+1)); print("A ok",N)
def isphi(p,D,q): return 2*p==q and 4*D==5*q*q
worst=(0,);cnt=0
for D in range(2,400):
    if isqrt(D)**2==D: continue
    for q in range(1,16):
        for p in range(-30,31):
            if fl(p,1,D,q)<0 or isphi(p,D,q): continue
            cnt+=1
            n=1
            while f(p,D,q,n)==1:
                n+=1
                assert n<10**6,(p,D,q)
            worst=max(worst,(n,p,D,q))
print("B parameters",cnt,"largest first failure (n,p,D,q)",worst)
fr=lambda x:x-x.to_integral_value(ROUND_FLOOR)
random.seed(1); c=d=viol=0
# parameters in (1,2), including ones very near phi
P=[(p,D,q) for D in range(2,200) if isqrt(D)**2!=D for q in range(1,10) for p in range(-20,21)
   if fl(p,1,D,q)==1 and not isphi(p,D,q)]
P=random.sample(P,400)
for k in range(2,9):       # phi+10^-k*sqrt5
    q=2*10**k; P.append((10**k,5*(10**k+2)**2,q))
for p,D,q in P:
    al=(p+Dc(D).sqrt())/q
    t=fr(al*al-al); dist=min(t,1-t)
    for n in range(1,150):
        c+=1; a=fl(p*n,n,D,q); b=fl((p*p+D)*n,2*p*n,D,q*q); v=al*(al*n-a)-(al*al*n-b)  # exact floors: alpha^2 n may be an integer
        assert (f(p,D,q,n)==1)==(0<v<=1)
    for m in range(1,3000):
        de=fr(al*m)
        if 4*de<min(al-1,2-al):
            j=int((1/de).to_integral_value('ROUND_CEILING'))
            i=int(((2-al)/de).to_integral_value('ROUND_CEILING'))
            ok=all(f(p,D,q,n)==1 for n in (m,j*m,(j-1)*m,1+i*m))
            d+=1
            if ok: assert dist<=5*de
            if not ok: viol+=1
print("C tests",c,"D triples",d,"with a violation",viol)
