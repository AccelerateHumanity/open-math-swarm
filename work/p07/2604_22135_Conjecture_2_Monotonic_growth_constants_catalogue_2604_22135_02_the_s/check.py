# Checks: (1) the recursion E against brute force; (2) the inequalities used for strictness.
import itertools
from functools import lru_cache
def avoid(p):
    n=len(p)
    return not any(p[i]<p[k]<p[j] for i in range(n) for j in range(i+1,n) for k in range(j+1,n))
def brute(m,n): return sum(1 for p in itertools.permutations(range(n)) if all(abs(p[i]-p[i+1])<=m for i in range(n-1)) and avoid(p))
@lru_cache(None)
def B(i,d): # binary trees with i nodes, left spine d
    if i==0: return int(d==0)
    if d==0: return 0
    return sum(B(a,d-1)*sum(B(i-1-a,e) for e in range(i-a)) for a in range(i))
@lru_cache(None)
def E(m,p,q,k):
    q=min(q,m); p=min(p,m)
    if k==0: return 1
    r=E(m,p+1,0,k-1) if q<m else 0
    for i in range(0,min(k,m-p)):
        for d in range(i+1):
            if B(i,d): r+=B(i,d)*E(m,d,q+i+1,k-1-i)
    return r
for m in range(1,8):
    for n in range(1,9): assert E(m,0,0,n-1)==brute(m,n),(m,n)
print("E ok")
def rate(m): return E(m,0,0,400)/E(m,0,0,399)
for m in range(1,8): print(m,E(m,0,0,400)**(1/400) if m<3 else rate(m))
# gains for system M=m+1, truncated series, x<1/alpha
for m in range(1,6):
    M=m+1; x=0.9/rate(M)
    H=lambda p,q:sum(E(M,p,q,k)*x**k for k in range(0,400))
    g=1+x**(m+2)
    for d in range(0,m):
        for Q in range(1,2*M+2): assert H(d,Q)>=g*H(d+1,Q)*(1-1e-9),("block",m,d,Q)
    for P in range(0,m+1): assert H(P,0)>=g*H(P,1)*(1-1e-9),("append",m,P)
print("gains ok")
