"""1) closed form of every iterate in the quotient, 2) step witnesses, for 1<=p,q<=PMAX, p+q>=3 (p=n-1,q=m-1);
3) independent brute force on real subsets (bitmasks), first labelled and first unlabelled-invariant return."""
import sys
from itertools import product, combinations, permutations
from orbit import orbit
def I0(p,q,a,b,i,j): return a+b+i+j<=2 and not(a and j) and not(b and i) and not(i and j)
def I1(p,q,a,b,i,j): return i<=1 and j<=1 and a+b<=1 and not(a and i) and not(b and j)
def I2(p,q,a,b,i,j): return (b+j==0) or (a+i==0) or (i+j==0)
def I3(p,q,a,b,i,j): return a+b<=1 and not(b and j==q) and not(a and i==p)
def I4(p,q,a,b,i,j):
    if a and b: return i+j+2<=p+q
    if b: return i<p or j+2<=q
    if a: return j<q or i+2<=p
    return i<p or j<q
def J(r):
    def f(p,q,a,b,i,j):
        if a and b: return i+j+2<=r
        if b: return (i+j<=r or (i==0 and j<=r+1)) and not (j==q and i+j==r)
        if a: return (i+j<=r or (j==0 and i<=r+1)) and not (i==p and i+j==r)
        return i+j<=r+1 or (i==0 and j<=r+2) or (j==0 and i<=r+2)
    return f
def closed(p,q,t): return [I0,I1,I2,I3,I4][t] if t<5 else (I0 if t==p+q+4 else J(p+q+4-t))
def main(M):
    for p in range(1,M+1):
        for q in range(1,M+1):
            if p+q<3: continue
            g=orbit(p+1,q+1); B=list(product((0,1),(0,1),range(p+1),range(q+1)))
            for t in range(p+q+5):
                F=next(g); f=closed(p,q,t)
                for x in B: assert bool(f(p,q,*x))==any(all(u<=v for u,v in zip(x,y)) for y in F),(p,q,t,x)
                if 2<=t<p+q+4: assert max(map(sum,F))>=3
    print("closed form ok up to n,m <=",M+1)
def brute(n,m):
    N=n+m; full=1<<N
    A=range(n); Bv=range(n,N)
    fac=[1<<i|1<<j for i,j in combinations(A,2)]+[1<<i|1<<j for i,j in combinations(Bv,2)]+[1|1<<n]
    F0=frozenset(fac)
    deg=lambda F: (sorted(bin(x).count('1') for x in F), sorted(tuple(sorted(bin(x).count('1') for x in F if x>>v&1)) for v in range(N)),
        sum(1 for a,b,c in combinations(range(N),3) if all(any(x&y==y for x in F) for y in (1<<a|1<<b,1<<b|1<<c,1<<a|1<<c))))
    d0=deg(F0); F=F0; t=0; inv=None
    while 1:
        up=bytearray(full)
        for x in F: up[x]=1
        for v in range(N):
            for S in range(full):
                if S>>v&1 and up[S^(1<<v)]: up[S]=1
        F=frozenset(S for S in range(full) if not up[S] and all(S>>v&1 or up[S|1<<v] for v in range(N)))
        t+=1
        if inv is None and deg(F)==d0: inv=t
        if F==F0: return inv,t
if __name__=="__main__":
    main(int(sys.argv[1]))
    for n in range(2,8):
        for m in range(n,8):
            if n+m<=11: r=brute(n,m); print(n,m,r); assert r==((1,2) if n+m==4 else (n+m+2,)*2)
