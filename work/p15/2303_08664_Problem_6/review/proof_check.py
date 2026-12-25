"""Independent finite checks for the proof (no Lean code used).
1. n<=3 atoms: enumerate every weak contact relation (C0)-(C3): overlap plus an up-closed
   symmetric set of disjoint non-zero pairs. Test (C4), (C6) and (GIA) over ALL subsets Y.
2. n=4 atoms, (C0)-(C4): contact is given by a graph on the atoms; test (GIA) on the largest
   Y for each x (enough, since a z for a larger Y serves a smaller one).
3. finite-cofinite algebra: contact axioms for overlap on all sets with threshold <=4.
"""
from itertools import combinations, product
def analyse(n, C, full):
    N=1<<n; top=N-1; R=range(N)
    ll=[[not C[x][top^y] for y in R] for x in R]
    c6=all(C[x][top^x] for x in range(1,top))
    def ok(x,Y): return any(ll[x][z] and all(ll[z][y] for y in Y) for z in R)
    gia=True
    for x in R:
        W=[y for y in R if ll[x][y]]
        Ys=([W] if not full else ([w for i,w in enumerate(W) if m>>i&1] for m in range(1<<len(W))))
        if not all(ok(x,Y) for Y in Ys): gia=False;break
    maxi=all(C[x][y]==(x!=0 and y!=0) for x in R for y in R)
    return c6,gia,maxi
for n in (1,2,3):
    N=1<<n; pairs=[(x,y) for x in range(1,N) for y in range(x+1,N) if x&y==0]
    cnt={}
    for bits in product([False,True],repeat=len(pairs)):
        S={p for p,b in zip(pairs,bits) if b}
        C=[[bool(x&y) or (min(x,y),max(x,y)) in S for y in range(N)] for x in range(N)]
        if not all(C[z][y] for z in range(N) for x in range(N) if C[z][x] for y in range(N) if x&y==x): continue
        c4=all(C[x][y] or C[x][z] for x in range(N) for y in range(N) for z in range(N) if C[x][y|z])
        k=(c4,)+analyse(n,C,True); cnt[k]=cnt.get(k,0)+1
    print("atoms",n,"counts by (C4,C6,GIA,maximal):",cnt)
    assert all((k[1] and k[2])==k[3] for k in cnt)
n=4;N=16;E=list(combinations(range(n),2));cnt={}
for m in range(1<<len(E)):
    adj=[1<<i for i in range(n)]
    for i,(a,b) in enumerate(E):
        if m>>i&1: adj[a]|=1<<b; adj[b]|=1<<a
    nb=[0]*N
    for x in range(N):
        for i in range(n):
            if x>>i&1: nb[x]|=adj[i]
    C=[[bool(nb[x]&y) for y in range(N)] for x in range(N)]
    k=analyse(n,C,False);cnt[k]=cnt.get(k,0)+1
print("atoms 4 (BCA) counts by (C6,GIA,maximal):",cnt)
assert all((k[0] and k[1])==k[2] for k in cnt)
# finite-cofinite: (mask on 0..3, tail) with tail = contains all k>=4
F=[(m,t) for m in range(16) for t in (0,1)]
le=lambda a,b:a[0]&~b[0]==0 and a[1]<=b[1]
C=lambda a,b:(a[0]&b[0])!=0 or (a[1]&b[1])==1
neg=lambda a:(15^a[0],1-a[1]); j=lambda a,b:(a[0]|b[0],a[1]|b[1]); z=(0,0)
assert all((not C(a,neg(b)))==le(a,b) for a in F for b in F)
assert all(not C(z,b) for b in F) and all(C(a,b) for a in F for b in F if a!=z and le(a,b))
assert all(C(a,b)==C(b,a) for a in F for b in F)
assert all(C(c,b) for a in F for b in F if le(a,b) for c in F if C(c,a))
assert all(C(a,b) or C(a,c) for a in F for b in F for c in F if C(a,j(b,c)))
print("finite-cofinite sample: contact axioms and (x<<y iff x<=y) hold")
