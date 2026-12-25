# Independent check of the reading of Conjecture 1.7 (arXiv:2501.13753): direct count straight from the paper's definitions.
from collections import Counter
def hooks(lam):   # set-of-boxes definition: boxes directly right or directly below, itself once
    S={(i,j) for i,r in enumerate(lam) for j in range(r)}
    return [[sum((i,y) in S for y in range(j,r))+sum((x,j) in S for x in range(i+1,len(lam))) for j in range(r)] for i,r in enumerate(lam)]
assert hooks((4,3,3,2,1))==[[8,6,4,1],[6,4,2],[5,3,1],[3,1],[1]]  # Figure 1.1b
def odd(n,m):
    if n==0: yield (); return
    for a in range(min(n,m),0,-1):
        if a%2:
            for r in odd(n-a,a): yield (a,)+r
L=[p for p in odd(13,13)]
c=Counter(h for p in L for row in hooks(p) for h in row)
print("n=13:",len(L),"partitions; b10,b11 =",c[10],c[11])
for p in L:
    f=[h for r in hooks(p) for h in r]
    if 10 in f or 11 in f: print(p,"tens",f.count(10),"elevens",f.count(11))
def count(lam,C):
    if not lam: return
    col=[0]*lam[0]
    for r in lam:
        for j in range(r): col[j]+=1
    for i,r in enumerate(lam):
        for j in range(r): C[r-j+col[j]-i-1]+=1
exc={k:[] for k in range(3,15)}
for n in range(0,37):
    C=Counter()
    for p in odd(n,n): count(p,C)
    for k in exc:
        if C[k]<C[k+1]: exc[k].append(n)
print("n<=36, exceptions b_k<b_{k+1}:",exc)
C=Counter()
for p in odd(82,82): count(p,C)
print("b_{2,3}(82), b_{2,4}(82) =",C[3],C[4],"(paper: 515393, 515487)")
