# Order-theoretic steps of the proof on finite chains (topology is discrete here, so continuity is NOT tested).
from itertools import combinations, product
import random
random.seed(1); n1=n2=0
def subs(A): return [frozenset(c) for k in range(1,len(A)+1) for c in combinations(A,k)]
for n in range(1,9):
    X=range(n); SX=subs(X)
    for Z in SX:
        z0=min(Z); r={x:min((z for z in Z if z>=x),default=z0) for x in X}
        assert all(r[z]==z for z in Z)
        for y,z,x in product(Z,Z,X):
            assert (y<r[x]<=z)==(y<x<=z); n1+=1
        g={T:random.choice(sorted(T)) for T in subs(sorted(Z))}
        for S in SX:
            w=g[frozenset(r[x] for x in S)]
            f=min(x for x in S if r[x]==w)
            if S<=Z: assert f==g[S]
            n2+=1
print("interval identity cases",n1,"selection cases",n2,"all ok")
