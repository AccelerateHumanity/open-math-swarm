# Referee check: L(q,k) < KM(q,k), falling factorial reading; mpmath 60 digits.
from fractions import Fraction as F
import mpmath as mp
mp.mp.dps=60
def ff(a,b):
    r=1
    for t in range(b): r*=a-t
    return r
def L(q,k):
    S=sum(F((q-1)**i, ff(q-2,i)) for i in range(1,k-1))
    return 1/(1+F(q,q-1)*S)
def KM(q,k):
    return min(mp.mpf(ff(q,j+1))/mp.mpf(q)**(j+1)*mp.log(mp.mpf(q-j)/(k-j-1))/mp.log(q) for j in range(k-1))
worst=(10,None); bad=[]
for q in range(3,401):
    for k in range(3,(q+3)//2+1):
        l=L(q,k); km=KM(q,k)
        r=km/mp.mpf(l.numerator)*l.denominator
        if r<=1: bad.append((q,k))
        if r<worst[0]: worst=(r,(q,k))
print("fails",bad[:10],len(bad)); print("worst",worst)
print("L(17,10)",float(L(17,10)),"KM",KM(17,10))
print("L(7,4)", L(7,4), "sum check", F(6,5)+F(36,20))
# Table I check k=3
for q in (3,4,64): print(q, L(q,3), KM(q,3))
# also pure power reading for comparison at (17,10)
S=sum(F(16**i,15**i) for i in range(1,9)); print("pure", float(1/(1+F(17,16)*S)))
