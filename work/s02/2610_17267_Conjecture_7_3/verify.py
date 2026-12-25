# Independent check (per-n solution enumeration) + test of the explicit witness construction for (770,3).
from math import gcd
def rep(a,b,n):
    for x in range(n//a+1):
        r=n-a*x
        if r%b==0 and gcd(x,r//b)==1: return (x,r//b)
    return None
assert rep(770,3,13090) is None and rep(770,9,82110) is None
assert all(c in (4,5,6,7,8) for c in range(4,9) if gcd(c,770)>1) and gcd(9,770)==1 and gcd(770,3)==1
S=[5,11,17,23,29]
def witness(n):  # the case analysis used in the Lean proof, n > 13090
    if n%3==2: return 1
    if n%3==0: return 3 if ((n-2310)//3)%3 else 9
    if n%2==1: return 2
    for p in S:
        if n%p: return p
    R=n//623645
    for u in range(1,8):
        x=6*R*u-1
        if all(x%p for p in S): return x
    raise Exception(n)
bad=0
for n in range(13091,3*10**6):
    x=witness(n); r=n-770*x
    if not(r>=0 and r%3==0 and gcd(x,r//3)==1): bad+=1; print("BAD",n,x)
print("witness failures in (13090,3e6):",bad)
# also stress the R-branch with multiples of 2*623645 that are 1 mod 3
for k in range(1,200000):
    n=2*623645*k
    if n%3!=1: continue
    x=witness(n); r=n-770*x
    assert r>=0 and r%3==0 and gcd(x,r//3)==1
print("R-branch ok; ratio",82110/13090)
