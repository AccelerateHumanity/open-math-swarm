from fractions import Fraction as F
from math import comb
def B(r,l,a): return sum((comb(r,i)*a**i)**l for i in range(r+1))
for l,a in [(8,F(1,7)),(12,F(1)),(6,F(1,3)),(7,F(1,7)),(3,F(1,20)),(2,F(1,100)),(1,F(1,1000)),(4,F(1,10)),(5,F(1,10)),(6,F(1,10))]:
    bad=[(r,float(F(r+1,r)**l*B(r-1,l,a)*B(r+1,l,a)/B(r,l,a)**2)) for r in range(1,60) if F(r+1,r)**l*B(r-1,l,a)*B(r+1,l,a)<B(r,l,a)**2]
    print(l,a,bad[:5])
