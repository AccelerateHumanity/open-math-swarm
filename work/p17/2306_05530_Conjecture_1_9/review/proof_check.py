"""Independent check of Conjecture 1.9 (arXiv:2306.05530) and of each step of the proof.
Every subset H of a box [0,k)^d minus 0 is tried as hole set; matrix invariants are
computed from actual (d+1)x(d+1) matrices as defined in the paper."""
from itertools import product
import random
def mat(a):
    n=len(a)+1
    return tuple((1,)+tuple(a) if i==0 else tuple(int(i==j) for j in range(n)) for i in range(n))
def mul(x,y):
    n=len(x); return tuple(tuple(sum(x[i][t]*y[t][j] for t in range(n)) for j in range(n)) for i in range(n))
def check(H,d,K):
    """H nonempty hole set in [0,K)^d. Returns equality flag."""
    big=[(a,mat(a)) for a in product(range(K+2),repeat=d)]
    one=mat((0,)*d); mx=lambda x:max(map(max,x))
    # generating number: every matrix with an entry >= K lies in S, so [0,K+2)^d suffices
    r=next(k for k in range(1,K+2) if all(a not in H for a,x in big if x==one or mx(x)>=k))
    cM=r**d
    spor={x for a,x in big if x==one or (a not in H and not (x==one or mx(x)>=r))}
    D=[a for a,_ in big if any(all(p<=q for p,q in zip(a,h)) for h in H)]
    c=len(D); n=sum(a not in H for a in D); nM=len(spor); g=len(H)
    assert all(max(h)<r for h in H) and all(max(a)<r for a in D)
    assert nM==cM-g and n==c-g and n>=1 and c<=cM
    assert nM*c-cM*n==g*(cM-c)>=0
    eq=cM*n==nM*c
    assert eq==((r-1,)*d in H)
    return eq
def closed(H,dec): return all(any(u in H or v in H for u,v in dec[h]) for h in H) if 0 else \
    all(all(u in H or v in H for u,v in dec[h]) for h in H)
def decs(pts):
    z=(0,)*len(pts[0]); out={}
    for h in pts:
        out[h]=[(u,tuple(p-q for p,q in zip(h,u))) for u in product(*[range(t+1) for t in h]) if u!=z and u!=h]
    return out
assert mul(mat((1,2,3)),mat((4,0,5)))==mat((5,2,8))   # phi is additive
for d,K in ((1,13),(2,2),(2,3),(2,4),(3,2),(4,2)):
    pts=[a for a in product(range(K),repeat=d) if any(a)]; dec=decs(pts); tot=eq=0
    for m in range(1,1<<len(pts)):
        H={p for i,p in enumerate(pts) if m>>i&1}
        if closed(H,dec): tot+=1; eq+=check(H,d,K)
    print("exhaustive d",d,"box",K,"monoids != M",tot,"equality",eq,flush=True)
random.seed(1)
for d,K,N in ((2,7,1500),(3,4,600)):
    pts=[a for a in product(range(K),repeat=d) if any(a)]; dec=decs(pts); eq=0
    for _ in range(N):
        # random set of allowed small generators; holes = points of the box not generated
        G=set(random.sample(pts,random.randint(0,len(pts)//3))); T=set()
        for p in sorted(pts,key=sum):
            if p in G or any(u in T and v in T for u,v in dec[p]): T.add(p)
        H=set(pts)-T
        if H: assert closed(H,dec); eq+=check(H,d,K)
    print("random d",d,"box",K,"samples",N,"equality",eq,flush=True)
# Example 6.12, from the 16 generators printed in Figure 4
G={(1,9),(1,8),(0,7),(1,7),(0,6),(1,6),(0,5),(0,4),(6,3),(7,3),(6,2),(7,2),(6,1),(7,1),(2,0),(5,0)}
L=14; T={(0,0)}
for p in sorted(product(range(L),repeat=2),key=sum):
    if any(p[0]>=q[0] and p[1]>=q[1] and (p[0]-q[0],p[1]-q[1]) in T for q in G): T.add(p)
H=set(product(range(L),repeat=2))-T
print("Ex 6.12 holes",len(H),sorted(H)); check(H,2,max(max(h) for h in H)+1)
r=max(max(h) for h in H)+1
D=[a for a in product(range(r),repeat=2) if any(a[0]<=h[0] and a[1]<=h[1] for h in H)]
print("r",r,"cM",r*r,"nM",r*r-len(H),"c",len(D),"n",len(D)-len(H))
