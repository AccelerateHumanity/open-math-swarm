# Counterexample kernel to Conj. 7.12 of arXiv 2609.09366:
# G(n,k)=1 except G(2,1)=0, G(n,1)=1-n^-3 (n>=3), G(n,2)=1-n^-2 (n>=3).
from fractions import Fraction as F
from mpmath import mp, mpf, mpc, power
def G(n,k):
    if k==1 and n==2: return F(0)
    if k==1 and n>=3: return 1-F(1,n**3)
    if k==2 and n>=3: return 1-F(1,n**2)
    return F(1)
def solve(r,N):
    a=[];A=[]
    for n in range(1,N+1):
        an=(r(n)-sum(a[k-1]*G(n,k) for k in range(1,n)))/G(n,n); a.append(an); A.append(sum(a))
    return A
N=60
A0=solve(lambda n: F(1) if n==1 else F(0),N)
assert all(A0[n-1]==F(1,n**3) for n in range(3,N+1)); print("A0(n)=n^-3 exactly for 3<=n<=",N)
for b in (-2,0,1,2,3,5):   # integer beta: exact check of A(n)=n^-b+n^-3+2^-b n^-2
    r=lambda n: F(1,1)/F(n)**b if b>=0 else F(n)**(-b)
    A=solve(r,N)
    assert all(A[n-1]==r(n)+F(1,n**3)+r(2)*F(1,n**2) for n in range(3,N+1))
print("forced formula exact for integer beta")
mp.dps=20
for z in (mpc(-0.5,3),mpc(-0.01,0),mpc(-2,-1)):
    for n in (10**3,10**4):
        s=sum((mpf(G(n,k).numerator)/G(n,k).denominator)*power(mpf(k)/n,-z-1) for k in range(1,n+1))*(-z/n)
        print(z,n,s)
