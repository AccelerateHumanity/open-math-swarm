# Exhaustive check of the finite combinatorial lemma over all 27^4 sign patterns.
import itertools
from collections import Counter
sg=[(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
R=list(itertools.product((0,1,-1),repeat=3)); Z=(0,0,0)
comp={(r,j):(all(s*x>=0 for s,x in zip(sg[j],r)) or all(s*x<=0 for s,x in zip(sg[j],r))) for r in R for j in range(4)}
P3=list(itertools.permutations(range(3))); P4=list(itertools.permutations(range(4)))
def classify(p):
    act=[[i for i in range(4) if p[i]!=Z and comp[p[i],j]] for j in range(4)]
    cov=[[[i for i in act[j] if p[i][k]] for k in range(3)] for j in range(4)]
    if any(not cov[j][k] for j in range(4) for k in range(3)): return 'nocover'
    used=[r!=Z for r in p]
    for k in range(3):
        if sum(used[i] and p[i][k]==0 for i in range(4))>=3: return 'dep'
    single=lambda i,l,m: any(cov[j][l]==[i] and cov[j][m]==[i] for j in range(4))
    vert=lambda i,k: p[i][k]!=0 and all(p[i][q]==0 for q in range(3) if q!=k)
    dbl=lambda i,l,q,k: any(cov[j][l]==[i] and cov[j][k]==[q] and set(act[j])=={i,q} for j in range(4))
    for a in P4:
        if all(vert(a[k],k) for k in range(3)): return 'A'
    if all(single(i,0,1) and single(i,1,2) for i in range(4)): return 'E'
    for (k,l,m) in P3:
        def e(i):
            if used[i] and p[i][l]==0==p[i][m]: return 0
            if single(i,l,m): return p[i][l]*p[i][m]
            return None
        v=[e(i) for i in range(4)]
        if None not in v and (v.count(1)==1 or v.count(-1)==1): return 'B'
        for a in P4:
            if vert(a[0],k) and p[a[1]][k]==0==p[a[2]][k] and single(a[1],l,m) and single(a[2],l,m) and p[a[1]][l]*p[a[1]][m]*p[a[2]][l]*p[a[2]][m]==-1: return 'C'
    for (k,l,m) in P3:
        for a in P4:
            i1,i2,i3,i4=a
            if used[i1] and used[i2] and used[i3] and used[i4] and p[i1][k]==p[i2][k]==0==p[i3][l]==p[i4][l] and dbl(i1,l,i3,k) and dbl(i2,l,i3,k) and dbl(i1,l,i4,k): return 'G'
            if used[i1] and used[i2] and used[i3] and p[i1][k]==0==p[i2][l]==p[i3][m] and dbl(i1,l,i2,k) and dbl(i1,m,i3,k) and dbl(i2,m,i3,l): return 'F'
    return 'BAD'
C=Counter();ex={}
for p in itertools.product(R,repeat=4):
    c=classify(p); C[c]+=1; ex.setdefault(c,p)
print(C); print(ex)
