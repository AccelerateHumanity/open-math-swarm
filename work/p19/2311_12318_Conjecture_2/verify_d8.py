# Independent check: A = Z_72 minus B, B = {0,6,24,30,36,42,48,66}; |A|=64 > 7*72/8=63; A has no projective 8-cube.
from math import gcd
M=72; d=8
B={x for x in range(M) if x==0 or gcd(x,M) in (6,24,36)}
A=[x not in B for x in range(M)]
print(sorted(B), sum(A))
def dfs(k,start,P):
    if k==d: return True
    for a in range(start,M):
        Q={(p+a)%M for p in P}
        if all(A[q] for q in Q) and dfs(k+1,a,P|Q): return True
    return False
print("8-cube in A:",dfs(0,1,{0}))
