# elementary bounds A(n,d): singleton/Hamming/Plotkin/doubling/parity; test greedy inequality for {0,1}^k
from functools import lru_cache
from math import comb
from fractions import Fraction as F
@lru_cache(None)
def A(n,d):
    if d<=1: return 2**n
    if d>n: return 1
    if d%2==1: return A(n+1,d+1)
    c=[2**(n-1) if d==2 else 2*A(n-1,d)]
    m=n-1; e=(d-2)//2           # A(n,d)=A(n-1,d-1): Hamming
    c.append(2**m//sum(comb(m,i) for i in range(e+1)))
    if 2*d>n: c.append(2*(d//(2*d-n)))
    if 2*d==n: c.append(4*d)
    # shortening  A(n,d)<=2^? ; averaging n: A(n,d)<=floor(2^n/2^(n-1)*A(n-1,d)) included
    return min(c)
def tab(n,d): # known exact values / upper bounds (Agrell-Vardy-Zeger, Brouwer table) for reference, even d
    T={(6,4):4,(7,4):8,(8,4):16,(9,4):20,(10,4):40,(11,4):72,(12,4):144,(13,4):256,(14,4):512,
       (9,6):4,(10,6):6,(11,6):12,(12,6):24,(13,6):32,(14,6):64,(15,6):128,(16,6):256}
    if d%2: n,d=n+1,d+1
    return min(A(n,d),T.get((n,d),10**99))
for name,B in(("elementary",A),("table",tab)):
  for k in range(4,41):
    p=[j**(k/2) for j in range(k+1)]
    R=sum((B(k,j)-2)*(p[j]-p[j-1]) for j in range(1,k+1) if B(k,j)>2)
    s=p[k]-p[k-1]
    print(name,k,round(R/p[k],3),round(s/p[k],3),R<=s)
