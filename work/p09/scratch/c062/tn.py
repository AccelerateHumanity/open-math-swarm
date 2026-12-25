# 2609.03081 Conj 3.17
from mpmath import mp, mpf, log, findroot
from math import comb,factorial,log as l
import sys
mp.dps=30
N=int(sys.argv[1])
S=[[1]]
for i in range(1,N//2+2): S.append([0]+[(S[i-1][k] if k<i else 0)*k+S[i-1][k-1] for k in range(1,i+1)])
F=[factorial(i) for i in range(N)]
def T(n,m): return sum((S[m][k]*F[k]*k**(n-2*m))**2 for k in range(1,m+1))
def ms(n):
    lo,hi=1e-9,n/2
    for _ in range(100):
        mid=(lo+hi)/2
        if l(mid+1)/l(1+1/mid)+2*mid<n: lo=mid
        else: hi=mid
    return lo
mx=0
for n in range(2,N+1):
    s=ms(n); m=max(1,int(s)-1); v=T(n,m) if 2*m<=n else 0
    c=[(T(n,j),j) for j in range(max(1,int(s)-1),min(n//2,int(s)+5)+1)]
    M=max(c)[0]; am=[j for t,j in c if t==M]
    for j in am:
        d=j-s; mx=max(mx,d)
        if not 0<d<2: print("FAIL",n,s,am)
        if d>1.0 and n%20==0 : print(n,round(d,4),end='; ')
print("max offset",mx)
