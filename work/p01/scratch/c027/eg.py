from math import gcd
N=600
row=[1];E=[1]
for n in range(1,N+1):
    nr=[0]*(n+1)
    for k in range(1,n+1): nr[k]=nr[k-1]+row[n-k]
    E.append(nr[n]); row=nr
from sympy import factorint
bad=[]
for n in range(1,N):
    g=gcd(E[n],E[n+1])
    if g>1: bad.append((n,g))
print(len(bad), bad[:30])
for n,g in bad[:30]:
    if g<10**12: print(n,factorint(g))
