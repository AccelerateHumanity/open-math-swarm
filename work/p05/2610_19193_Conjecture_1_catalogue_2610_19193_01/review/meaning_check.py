# Sanity checks of the Lean definitions of IsMondrian / defect (arXiv:2610.19193 Conj. 1).
# (1) paper family: 7 positive integer sides, exact cover, pairwise noncongruent, defect 280, area = n^2
# (2) exact M_7(n) for small n by exhaustive skyline search (integer positions), showing where 7-partitions exist
import sys
def family(j):
    p,q=13,3
    for _ in range(j): p,q=170*p+741*q,39*p+170*q
    n=105*q;a=7*(7*q-p);b=42*q;c=7*(7*q+p);d=5*(8*q-p);e=5*(13*q-p);f=15*(7*q+p)//2
    return n,[(a,0,n,d),(0,0,a,f),(0,f,c,n),(c,e,n,n),(b,d,n,e),(a,d,b,f),(b,e,c,f)]
for j in range(6):
    n,R=family(j)
    ar=[(x2-x)*(y2-y) for x,y,x2,y2 in R]
    assert all(0<=x<x2<=n and 0<=y<y2<=n for x,y,x2,y2 in R) and sum(ar)==n*n
    assert all(min(A[2],B[2])<=max(A[0],B[0]) or min(A[3],B[3])<=max(A[1],B[1]) for i,A in enumerate(R) for B in R[:i])
    assert len({tuple(sorted((x2-x,y2-y))) for x,y,x2,y2 in R})==7
    print("family",j,n,"defect",max(ar)-min(ar))
def M(n,k):
    best=[n*n+1]
    sky=[0]*n
    used=set()
    def rec(m,lo,hi,left):
        y=min(sky)
        if y==n:
            if m==k: best[0]=hi-lo
            return
        r=k-m
        if r==0 or left>r*(lo+best[0]-1) or left<r*(hi-best[0]+1): return
        x=sky.index(y);w=0
        while x+w<n and sky[x+w]==y:
            w+=1
            for h in range(1,n-y+1):
                A=w*h;l=min(lo,A);g=max(hi,A)
                if g-l>=best[0]:
                    if A>hi: break
                    continue
                key=(min(w,h),max(w,h))
                if key in used: continue
                used.add(key)
                for t in range(x,x+w): sky[t]=y+h
                rec(m+1,l,g,left-A)
                for t in range(x,x+w): sky[t]=y
                used.remove(key)
    rec(0,n*n+1,0,n*n)
    return best[0] if best[0]<=n*n else None
for n in range(3,int(sys.argv[1])+1): print("M_7(%d) ="%n,M(n,7),flush=True)
