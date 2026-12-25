from fractions import Fraction as F
from math import comb
import sys
def seq(m,l,a):
    out=[];top=0
    for r in range(m+1):
        top+=(comb(m,r)*a**r)**l
        out.append(F(top)/sum((comb(r,i)*a**i)**l for i in range(r+1)))
    return out
for l,a in [(3,F(1,20)),(2,F(1,20)),(2,F(1,100)),(1,F(1,100)),(12,F(1)),(20,F(1)),(8,F(1,7))]:
    fails=[]
    for m in list(range(2,60))+[80,100,150]:
        S=seq(m,l,a)
        f=[r for r in range(1,m) if S[r]**2<S[r-1]*S[r+1]]
        if f: fails.append((m,f[:4]))
    print(l,a,fails[-6:],len(fails),flush=True)
