"""Finite sanity checks of the argument (not a proof).
Part A: on every chain {0..n-1}, n<=7, every nonempty Z, the order facts used about r.
Part B: on the same chains, for every weak selection g on Z (at most 6 pairs), that
f(S) = min(S n r^-1(g(r S))) extends g and has the two-case description of the write-up."""
from itertools import combinations, product

def retr(X,Z):
    z0=min(Z)
    return {x:min([z for z in Z if z>=x],default=z0) for x in X}
A=0; B=0
for n in range(1,8):
    X=range(n)
    for k in range(1,n+1):
        for Z in combinations(X,k):
            r=retr(X,Z)
            assert all(r[z]==z for z in Z)
            for y in Z:
                for z in Z:
                    for x in X:
                        assert (y<r[x]<=z)==(y<x<=z); A+=1
            pairs=list(combinations(Z,2))
            if len(pairs)>6: continue
            for c in product((0,1),repeat=len(pairs)):
                g={frozenset(p):p[i] for p,i in zip(pairs,c)}
                for z in Z: g[frozenset([z])]=z
                def f(S):
                    t=g[frozenset(r[x] for x in S)]
                    return min(x for x in S if r[x]==t)
                for S in g: assert f(S)==g[S]
                for x,y in combinations(X,2):
                    v=f((x,y))
                    if r[x]!=r[y]: assert v in (x,y) and r[v]==g[frozenset((r[x],r[y]))]
                    else:
                        assert v==x
                        # box around (x,y) inside the common fibre C
                        C=[t for t in X if r[t]==r[x]]
                        assert all(f((u,w))==u for u in C if u<=x for w in C if w>x)
                    B+=1
print("order facts checked:",A,"; pair/selection checks:",B)
