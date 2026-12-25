# For D-regular F on n vertices: is every rank p handled by the bounds of the write-up?
from fractions import Fraction as Q
def rmin(e):
    r=0
    while r*(r+1)//2<e: r+=1
    return r
def codim(p,r):
    h=p//2
    if h>=r: return r*(r+1)//2
    return h*r-h*(h-1)//2 if p%2==0 else (h+1)*r-h*(h+1)//2
def bound(p,n,D):   # upper bound for dim{C: supp in F, rank p}
    q=min(Q(p),Q(n,2)); L=q*(1-q/n)/2
    b1=p*D*(1-Q(p,2*n))+L
    b1=b1.numerator//b1.denominator
    b2=p*D-(p+1)//2
    return min(b1,b2,n*D//2)
def ok(n,D):
    r=rmin(n*D//2)
    return all(bound(p,n,D)<=codim(p,r) for p in range(2,min(n,2*r-1)+1))
def thmB(n,D):
    r=rmin(n*D//2);t=r-2*D
    return t>=1 and 2*t*t+t>=r+2
if __name__=="__main__":
    tot=0
    for D in range(1,41):
        bad=[n for n in range(4*D-2,17*D+20) if n*D%2==0 and not ok(n,D)]
        print("D",D,"open n:",(bad[0],bad[-1],len(bad)) if bad else None)
        for n in range(4*D-2,17*D+20):
            if n*D%2==0 and thmB(n,D): assert ok(n,D),(n,D)
    import math
    for D in list(range(1,3000)):
        # smallest n0 with D<=n/4-c sqrt n : check theorem C  D<=n/4-sqrt(n)  => A or B
        n=4*D
        while (n-4*D)<0 or (n-4*D)**2<16*n: n+=1
        for m in range(n,n+60+n//20):
            if m*D%2: continue
            r=int((math.isqrt(4*m*D+1)-1)//2)
            while r*(r+1)<m*D: r+=1
            t=r-2*D
            assert (t>=1 and 2*t*t+t>=r+2) or r>=4*D-4,(m,D)
    print("theorem C checked")
