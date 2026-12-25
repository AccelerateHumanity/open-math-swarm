# Independent brute-force test of the relation-algebra axioms used in Swarm.IsRepresentation,
# on Z_41 minus {0}, for all pairs of the 32 elements of E_5({2,3}), and of the algebra itself.
import itertools
p=41; H={pow(x,4,p) for x in range(1,p)}
g=next(g for g in range(2,p) if len({pow(g,k,p) for k in range(40)})==40)
c=[0]*p
for k in range(40): c[pow(g,k,p)]=k%4+1
P=range(1,p)
def cyc(a,b,d):
    if a==0: return b==d
    if b==0: return a==d
    if d==0: return a==b
    return not(a==b==d)
A=range(5)
prod=[[sum(1<<d for d in A if cyc(a,b,d)) for b in A] for a in A]
els=range(32)
def rp(X,Y):
    r=0
    for a in A:
        if X>>a&1:
            for b in A:
                if Y>>b&1: r|=prod[a][b]
    return r
# algebra: associative
assert all(rp(rp(X,Y),Z)==rp(X,rp(Y,Z)) for X in els for Y in els for Z in els)
atom=[{x:sum(1<<z for z in P if c[(x-z)%p]==a) for x in P} for a in A]
rep=[{x:sum(atom[a][x] for a in A if X>>a&1) for x in P} for X in els]
def comp(R,S):
    out={}
    for x in P:
        m=0
        for z in P:
            if R[x]>>z&1: m|=S[z]
        out[x]=m
    return out
assert len({tuple(r.values()) for r in rep})==32
assert all(comp(rep[X],rep[Y])==rep[rp(X,Y)] for X in els for Y in els)
assert all((rep[X][x]>>y&1)==(rep[X][y]>>x&1) for X in els for x in P for y in P)
assert all(rep[1][x]==1<<x for x in P)
print("ok: 5 atoms, associative, all 1024 products preserved, points",len(P),"H",sorted(H))
