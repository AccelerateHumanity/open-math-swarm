"""Exact numbers M(y) of common neighbours of x=id and y in A(n,k,r), for every type of y, for all n at once.
y on Delta = {i: y_i != i} is a union of cycles (len>=2) and paths (len>=1, ending outside [k]); m=n-k.
M(y) = sum_a C(k-d, r-d+a) E_a(y),  E_a = sum over F in Delta,|F|=a (fixed by z) of the number of z moving exactly
R, |R|=r, R cap Delta = Delta-F, that agree with y in exactly a places of Delta-F.
Inclusion-exclusion over matchings in the board {(j,j)} u {(j,y_j)}: weight (-1) for (j,j), (u-1) for (j,y_j)."""
from math import comb, factorial
from functools import lru_cache
from collections import defaultdict
# component polynomial: dict (s=#F, e=#Y edges, i=#I edges) -> count
@lru_cache(None)
def comp(kind,L):
    # positions 0..L-1, y_j=j+1 (cycle: mod L; path: last target external). state: is value j+1 already used by Y edge of j
    out=defaultdict(int)
    for first in ((0,1) if kind=='c' else (0,)):   # first: value 0 used by Y edge of L-1 (cycle)
        # state: usedval(0/1); F0 = position 0 in F
        for F0 in (0,1):
            st={(first,None,0,0,0):1}   # usedval of current j, (unused), s,e,i
            cur={(first,0,0,0):1}
            for j in range(L):
                nx=defaultdict(int)
                for (uv,s,e,i),c in cur.items():
                    if j>0 or F0==1:
                        if not uv: nx[(0,s+1,e,i,)]+=c       # j in F: value j must not be used
                    if j>0 or F0==0:
                        nx[(0,s,e,i)]+=c                      # j moved, no board edge
                        if not uv: nx[(0,s,e,i+1)]+=c         # I edge
                        nx[(1,s,e+1,i)]+=c                    # Y edge uses value j+1
                cur=nx
            for (uv,s,e,i),c in cur.items():
                if kind=='c':
                    if uv==first: out[(s,e,i)]+=c
                else: out[(s,e,i)]+=c
    return dict(out)
def mul(A,B):
    o=defaultdict(int)
    for (a,b,c),x in A.items():
        for (d,e,f),y in B.items(): o[(a+d,b+e,c+f)]+=x*y
    return dict(o)
def poly(cyc,pat):
    P={(0,0,0):1}
    for L in cyc:P=mul(P,comp('c',L))
    for L in pat:P=mul(P,comp('p',L))
    return P
def E(P,d,r,m):
    """list of (a,E_a) with nonempty range"""
    res={}
    byS=defaultdict(list)
    for (s,e,i),c in P.items(): byS[s].append((e,i,c))
    for a in range(0,d//2+1):
        if d-a>r: continue
        free=r-(d-a); t=0          # free = |R - Delta| : there only I edges
        for e,i,c in byS[a]:
            if e<a: continue
            w=comb(e,a)*(-1)**(e-a)*(-1)**i*c
            t+=w*sum((-1)**q*comb(free,q)*factorial(r+m-e-i-q)//factorial(m) for q in range(free+1))
        res[a]=t
    return res
def M(P,d,n,k,r):
    return sum(comb(k-d,r-d+a)*v for a,v in E(P,d,r,n-k).items() if k>=d and r-d+a<=k-d)
def parts(n,mn):
    if n==0: yield ();return
    for x in range(mn,n+1):
        for q in parts(n-x,x): yield (x,)+q
def types(d,maxpaths):
    for c in range(d+1):
        for cy in parts(c,2):
            for pa in parts(d-c,1):
                if len(pa)<=maxpaths: yield cy,pa
