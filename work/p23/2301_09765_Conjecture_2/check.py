# Exact check of the identity and of each step of the proof.
from math import factorial
def C(a,k):
    if k<0: return 0
    p=1
    for i in range(k): p*=a-i
    return p//factorial(k)
def L(n,r,s): return sum(C(2*n-2*k+s,n-k)*C(2*k+r,k) for k in range(n+1))
def S(a,m): return sum(C(a,m-2*k) for k in range(m//2+1))
for n in range(15):
    assert L(n,-n-1,-n-1)==S(0,n)==(n%2==0)
    for r in range(-35,36):
        for s in range(-35,36):
            assert L(n,r,s)==S(2*n+2+r+s,n)
            if n: assert L(n,r+1,s)==L(n,r,s)+L(n-1,r+2,s)
print("ok: 0<=n<=14, |r|,|s|<=35")
