# Independent verification of the counterexample.
# (1) Z_16, B={0,4,12}: every 5-tuple has a nonempty subset sum in B (full brute force, numpy).
# (2) Z_80, A={x: x mod 16 not in {0,4,12}}: |A|=65 > 4*80/5=64 and A contains no projective 5-cube (exhaustive DFS over multisets).
import numpy as np, itertools
N=16; B=np.zeros(N,bool); B[[0,4,12]]=True
g=np.array(list(itertools.product(range(N),repeat=5)),dtype=np.int64)  # 16^5 tuples
hit=np.zeros(len(g),bool)
for r in range(1,6):
    for I in itertools.combinations(range(5),r):
        hit|=B[g[:,list(I)].sum(1)%N]
print("(1) tuples:",len(g),"all hit B:",bool(hit.all()))
M=80; A=[x%16 not in (0,4,12) for x in range(M)]
print("(2) |A| =",sum(A),"bound 4*80/5 =",4*80/5)
found=[]
def dfs(k,start,P):
    if k==5: return True
    for a in range(start,M):
        Q=[(p+a)%M for p in P]
        if all(A[q] for q in Q):
            if dfs(k+1,a,P+Q): found.append(a); return True
    return False
print("(2) 5-cube found in A:",dfs(0,0,[0]))
