# brute test of Conj 5 (Prasad-Ram) of 2605.01747: sigma^T vs sum, over F_p; bitless generic subspace enumeration p=2
import itertools, random, sys
from fractions import Fraction
def subspaces(n,k):
    # reduced echelon over F2 rows as bitmasks
    for piv in itertools.combinations(range(n),k):
        free=[(r,c) for r,p in enumerate(piv) for c in range(p+1,n) if c not in piv]
        for bits in range(1<<len(free)):
            rows=[1<<p for p in piv]
            for i,(r,c) in enumerate(free):
                if bits>>i&1: rows[r]|=1<<c
            yield tuple(rows)
def rank(vs):
    b=[]
    for v in vs:
        for w in b: v=min(v,v^w)
        if v: b.append(v)
    return len(b)
def app(T,v):
    r=0;i=0
    while v:
        if v&1: r^=T[i]
        v>>=1;i+=1
    return r
def test(m,T):
    n=3*m
    inv={k:[W for W in subspaces(n,k) if rank(list(W)+[app(T,w) for w in W])==k] for k in range(n+1)}
    sig=sum(rank(list(W)+[app(T,w) for w in W]+[app(T,app(T,w)) for w in W])==n for W in subspaces(n,m))
    Y={}
    for a in range(n+1):
        for b in range(a,n+1):
            Y[a,b]=sum(1 for W in inv[a] for V in inv[b] if rank(W+V)==b)
    t=[Fraction(0)]*3
    for (a,b),y in Y.items():
        i,j,k=a,b-a,n-b
        r=(j+2*k)%3;g=2*j+k if r==2 else j+2*k
        e=(i*(i-1)+j*(j-1)+k*(k-1))//2-g
        t[r]+=Fraction(2)**(e//3)*y
    assert t[1]==t[2]
    return sig,t[0]-t[1]
random.seed(1)
S=set()
for T in itertools.product(range(8),repeat=3): S.add(test(1,T))
print("m=1,q=2 (sigma, sum):",sorted(S))
S=set()
Ts=[tuple(random.randrange(64) for _ in range(6)) for _ in range(25)]
Ts+=[(2,4,8,16,32,0),(2,4,0,16,32,0),(2,0,8,0,32,0),(1,2,4,8,16,0),(2,4,1,16,32,8),(2,3,8,12,32,48),(1,3,4,12,16,48)]
for T in Ts: S.add(test(2,T))
print("m=2,q=2:",sorted(S))
