# Independent recheck of the finite lemma over all 27^4 raw sign patterns (no reduction by global sign).
# (0,0,0) also stands for "g_i is not on the boundary of the octahedron".
from itertools import product, permutations
from collections import Counter
S=[(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1)]
R=list(product((-1,0,1),repeat=3))
act={}
for r in R:
    for j,s in enumerate(S):
        pr={s[k]*r[k] for k in range(3)}-{0}
        act[r,j]=len(pr)==1            # nonzero pattern, all nonzero products of one sign
supp={r:[frozenset(k for k in range(3) if r[k]) if act[r,j] else frozenset() for j in range(4)] for r in R}
def bits(r): return sum(1<<(3*j+k) for j in range(4) for k in supp[r][j])
B={r:bits(r) for r in R}
P4=list(permutations(range(4))); P3=list(permutations(range(3)))
def cases(p):
    who=[[[i for i in range(4) if k in supp[p[i]][j]] for k in range(3)] for j in range(4)]
    acts=[{i for i in range(4) if act[p[i],j]} for j in range(4)]
    nz=[any(r) for r in p]
    z=lambda i,k: nz[i] and p[i][k]==0
    v=lambda i,k: nz[i] and all(p[i][q]==0 for q in range(3) if q!=k)
    sg=lambda i,l,m: any(who[j][l]==[i]==who[j][m] for j in range(4))
    db=lambda i,l,q,k: any(who[j][l]==[i] and who[j][k]==[q] and acts[j]=={i,q} for j in range(4))
    pr=lambda i,l,m: p[i][l]*p[i][m]
    out=set()
    if any(sum(z(i,k) for i in range(4))>=3 for k in range(3)): out.add(1)
    if any(all(v(a[k],k) for k in range(3)) for a in P4): out.add(2)
    if all(sg(i,0,1) and sg(i,1,2) for i in range(4)): out.add(3)
    for l,m in ((0,1),(0,2),(1,2)):
        k=3-l-m
        for i in range(4):
            if sg(i,l,m) and all((z(q,l) and z(q,m)) or (sg(q,l,m) and pr(q,l,m)==-pr(i,l,m)) for q in range(4) if q!=i): out.add(4)
        mids=[i for i in range(4) if z(i,k) and sg(i,l,m)]
        for i in mids:
            for q in mids:
                if pr(i,l,m)==-pr(q,l,m) and any(v(o,k) for o in range(4) if o not in(i,q)): out.add(5)
    for k,l,m in P3:
        for a,b,c,d in P4:
            if z(a,k) and z(b,k) and z(c,l) and z(d,l) and db(a,l,c,k) and db(b,l,c,k) and db(a,l,d,k): out.add(6)
    for a,b,c,d in P4:
        if z(a,0) and z(b,1) and z(c,2) and db(a,1,b,0) and db(a,2,c,0) and db(b,2,c,1): out.add(7)
    return out
tot=cov=bad=0; first=Counter(); only=Counter()
for p in product(R,repeat=4):
    tot+=1
    if B[p[0]]|B[p[1]]|B[p[2]]|B[p[3]]!=4095: continue
    cov+=1; c=cases(p)
    if not c: bad+=1; print("UNCOVERED",p)
    else:
        first[min(c)]+=1
        if len(c)==1: only[min(c)]+=1
print("total",tot,"cover",cov,"uncovered",bad); print("first case",dict(first)); print("needed only",dict(only))
