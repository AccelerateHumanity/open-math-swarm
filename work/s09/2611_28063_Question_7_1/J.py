from fractions import Fraction as F
from itertools import permutations
from math import factorial as f, comb
def st(x):
    s=sorted(x); return tuple(s.index(v)+1 for v in x)
def N(U,V,d):
    k=len(U)
    if st(U[d:])!=st(V[:k-d]): return 0
    su=sorted(U[d:]); sv=sorted(V[:k-d])
    a=[0]*(k-d+1); b=[0]*(k-d+1)
    for u in U[:d]: a[sum(s<u for s in su)]+=1
    for v in V[k-d:]: b[sum(s<v for s in sv)]+=1
    r=1
    for x,y in zip(a,b): r*=comb(x+y,x)
    return r
if __name__=="__main__":
  for k,lam in((4,F(8,7)),(5,F(51,50)),(6,F(1003,1000)),(7,F(10005,10000))):
      p=F(2,f(k)); print(k,"lam ok",lam*(1-p*lam**(k-1))>=1)
      L=[]
      for A in permutations(range(1,k+1)):
          B=(A[-1],)+A[:-1]
          d1=N(A,A,1)+N(B,A,1)-N(A,B,1)-N(B,B,1)
          J=F(d1,k+1)-sum(lam**(d-1)*F(f(k)*(N(A,B,d)+N(B,B,d)),f(k+d)) for d in range(2,k))-lam**(k-1)*F(2,f(k))
          L.append((float(J),A,d1))
      L.sort(); print(L[:10],sum(x[0]<=0 for x in L))
  