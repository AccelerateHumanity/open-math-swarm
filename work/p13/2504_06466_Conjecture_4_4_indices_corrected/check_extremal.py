# Independent check of s(2j+1,j+1) = sum_i E2(j,i) 2^i  (repaired indices) and of the steps of the published proof.
from itertools import combinations
from math import comb
from functools import lru_cache
def direct(n,k):
    # packed words over {0..h}, all letters used, run heads strictly increasing, exactly k runs
    def count(h):
        full=(1<<(h+1))-1
        @lru_cache(None)
        def go(pos,last,head,runs,mask):
            if runs>k: return 0
            if pos==n: return int(runs==k and mask==full)
            t=0
            for c in range(h+1):
                if c>last: t+=go(pos+1,c,head,runs,mask|1<<c)
                elif c>head: t+=go(pos+1,c,c,runs+1,mask|1<<c)
            return t
        return sum(go(1,c,c,1,1<<c) for c in range(h+1))
    return sum(count(h) for h in range(n))
def e(j,m):
    p=[1]+[0]*j
    for i in range(1,m+1):
        for r in range(j,0,-1): p[r]+=i*p[r-1]
    return p[j]
def blocks(j): # sum over h of the binomial inversion of m -> e_j(1..m)
    ev=[e(j,m) for m in range(2*j+1)]
    return sum((-1)**(h-m)*comb(h,m)*ev[m] for h in range(2*j+1) for m in range(h+1))
def rows(J):
    r=[1]; yield r
    for j in range(1,J+1):
        g=lambda i: r[i] if 0<=i<len(r) else 0
        r=[i*g(i)+(2*j-i)*g(i-1) for i in range(j+1)]; yield r
def stirling(j):  # descents incl. final position, by exhaustive generation (insert the adjacent pair jj)
    W={()}
    for a in range(1,j+1): W={w[:p]+(a,a)+w[p:] for w in W for p in range(len(w)+1)}
    c=[0]*(j+1)
    for w in W: c[(1 if w else 0)+sum(x>y for x,y in zip(w,w[1:]))]+=1
    return c
R=list(rows(40))
for j in range(7): assert stirling(j)==R[j]
print("E2 rows = Stirling permutation descents, j<=6; rows",R[:5])
rhs=[sum(x<<i for i,x in enumerate(r)) for r in R]
for j in range(1,41): assert blocks(j)==rhs[j]
print("block formula = RHS for j=1..40")
for j in range(1,7):
    d=direct(2*j+1,j+1); print(j,d,rhs[j]); assert d==rhs[j]
print("printed version at j=2: s(5,1) =",direct(5,1),"; printed RHS =",sum(R[5][i]<<i for i in range(2)))
