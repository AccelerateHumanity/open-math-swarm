# Independent forward substitution on the kernel as defined in Lean (Gc), exact rationals.
from fractions import Fraction as F
def G(n,k):
    if k==1: return F(0) if n==2 else (1-F(1,n**3) if n>=3 else F(1))
    if k==2 and n>=3: return 1-F(1,n**2)
    return F(1)
def solve(r,N):
    a=[0]
    for n in range(1,N+1):
        a.append((r(n)-sum(a[k]*G(n,k) for k in range(1,n)))/G(n,n))
    A=[F(0)]
    for x in a[1:]: A.append(A[-1]+x)
    return A
N=60
# Green matrix columns H(n,m): partial sums for impulse at m
for m in range(1,8):
    A=solve(lambda n:F(int(n==m)),N)
    exp=lambda n: F(1,n**3) if m==1 else F(1,n**2) if m==2 else F(0)
    assert all(A[n]==exp(n) for n in range(max(3,m+1),N+1)),m
    print(m,[str(x) for x in A[1:7]])
for b in (-3,-1,0,1,2,3,4,7):
    A=solve(lambda n:F(n)**(-b),N)
    assert all(A[n]==F(n)**(-b)+F(1,n**3)+F(2)**(-b)/n**2 for n in range(3,N+1))
print("exact formulas ok")
for z in (-1,-.5,-.5+3j,-2+1j):
    print(z,[(-z/n)*sum(float(G(n,k))*complex(k/n)**(-z-1) for k in range(1,n+1)) for n in (100,10000)])
