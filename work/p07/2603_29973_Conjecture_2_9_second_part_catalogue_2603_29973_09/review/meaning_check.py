# exact rational check of Conjecture 2.9 (both displays' sums) for small p; independent of check.py
from fractions import Fraction as F
from math import comb
def T(n,b,c): return sum(comb(n,2*j)*comb(2*j,j)*b**(n-2*j)*c**j for j in range(n//2+1))
def brute(n,b,c):
    a=[1]
    for _ in range(n):
        r=[0]*(len(a)+2)
        for i,v in enumerate(a): r[i]+=c*v; r[i+1]+=b*v; r[i+2]+=v
        a=r
    return a[n]
assert all(T(n,b,c)==brute(n,b,c) for n in range(25) for b,c in((13,12),(7,3)))
def isp(n): return n>1 and all(n%d for d in range(2,int(n**.5)+1))
N=400
t=[comb(2*k,k)*T(k,13,12)*T(2*k,7,3) for k in range(N)]
print("p=3 exact:",sum(F(k*t[k],74**(2*k)) for k in range(3)), [F(k*t[k],74**(2*k)) for k in range(3)])
bad=[]
for p in range(3,N):
    if isp(p) and p%4==3:
        r=sum(k*t[k]*pow(74,-2*k,p) for k in range(p))%p
        if r: bad.append((p,r))
print("p=3 mod 4, p<400, nonzero residues:",bad)
q=9
print("first display, p=3: sum without k mod 9 =",sum(t[k]*pow(74,-2*k,q) for k in range(3))%q)
