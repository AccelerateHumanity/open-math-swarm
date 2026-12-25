# Independent numeric check of L(q,k) < KM(q,k) and of the hand lemmas used in solution.lean
from math import log
def falling(a,i):
    p=1
    for t in range(i): p*=a-t
    return p
def L(q,k):
    S=sum((q-1)**i/falling(q-2,i) for i in range(1,k-1))
    return 1/(1+q/(q-1)*S)
def KM(q,k):
    return min(falling(q,j+1)/q**(j+1)*log((q-j)/(k-j-1))/log(q) for j in range(k-1))
worst=9
for k in range(3,41):
    for q in range(2*k-3,600):
        a,b=L(q,k),KM(q,k)
        assert a<b,(q,k)
        worst=min(worst,b/a)
print("min KM/L ratio over k<=40,q<600:",worst)
print("Table k=3:",[ (q,L(q,3),KM(q,3)) for q in (3,4,5)])
# pow_key: ((c+m)/m)^(2m+1) >= (2c+1)^2 for 1<=m<=c, c>=2 (exact rationals)
from fractions import Fraction as Fr
for c in range(2,120):
    for m in range(1,c+1):
        assert Fr(c+m,m)**(2*m+1)>=(2*c+1)**2,(c,m)
# j0_pow: (q/n)^n >= q for q>=2n-1 except (n,q)=(2,3),(3,5)
for n in range(2,80):
    for q in range(2*n-1,400):
        ok=Fr(q,n)**n>=q
        if not ok: print("j0 exception n,q=",n,q)
print((Fr(3,2))**3>=3, Fr(5,3)**11>=125, 2**5>=3**3)
