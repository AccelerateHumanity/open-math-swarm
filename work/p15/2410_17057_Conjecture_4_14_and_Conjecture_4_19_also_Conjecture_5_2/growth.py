"""A(p,q) = preimages of the permutation coded d^p (ud)^q followed by the maximum: recursion, generating function, growth."""
from family import G, perm, sc
import math
from functools import lru_cache
@lru_cache(None)
def A(p,q):
    if p==0: return 1 if q==0 else A(2,q-1)
    if q==0: return 2**(p-1)
    return sum(A(p,q-j)*A(0,j-1) for j in range(1,q))+sum(A(p-i,0)*A(i,q-1) for i in range(0,p+1))
for p in range(0,13):
    for q in range(0,8):
        if p+q: assert A(p,q)==G('d'*p+'ud'*q),(p,q)
for n in range(4,200): assert 32*A(n-3,1)==n*2**n
# series identity  Ttilde*(1-y-y*E-y*x/(1-2x)) = x/(1-2x)
N=14
for p in range(1,N):
    for q in range(N):
        s=A(p,q)-(A(p,q-1) if q else 0)-sum(A(0,j)*A(p,q-1-j) for j in range(q))-(sum(2**(i-1)*A(p-i,q-1) for i in range(1,p)) if q else 0)
        assert s==(2**(p-1) if q==0 else 0)
import sys; sys.setrecursionlimit(10**6)
for m in (50,100,200,300):
    v=[(A(m-2*q,q),q) for q in range(0,m//2)]
    s=sum(a for a,_ in v); print(m,"best q",max(v)[1],"rate of max",math.exp(math.log(max(v)[0])/m),"rate of sum",math.exp(math.log(s)/m))
    s2=sum(A(m+1-2*q,q) for q in range(0,(m+1)//2)); print("   ratio of consecutive sums",s2/s)
print((3+3**.5)/2)
