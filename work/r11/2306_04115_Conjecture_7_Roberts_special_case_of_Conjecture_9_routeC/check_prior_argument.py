# independent test of each step of the published argument (mo-75585) on random families of k-sets
import random, itertools
from math import comb
from fractions import Fraction as Q
random.seed(11); n=0
def w(k,j): return Q(1,comb(k+j,k))
pc=lambda x: bin(x).count('1')
for _ in range(1500):
    v=random.randint(2,8); k=random.randint(1,v)
    S=[sum(1<<i for i in c) for c in itertools.combinations(range(v),k)]
    ts=[t for t in range(k,v+1)]; t=random.choice(ts); F=random.sample(S,comb(t,k))
    U={0}
    for g in F: U|={u|g for u in U}
    U.discard(0)
    V=0
    for g in F: V|=g
    B={}
    for A in F:                       # inclusion-minimal set avoiding A, meeting all others
        T=V&~A
        assert all(T&C for C in F if C!=A)
        pts=[i for i in range(v) if T>>i&1]; random.shuffle(pts)
        for i in pts:
            X=T&~(1<<i)
            if all(X&C for C in F if C!=A): T=X
        B[A]=T
    assert sum(w(k,pc(B[A])) for A in F)<=1
    tot=Q(0)
    for A in F:
        tr={u&B[A] for u in U if u&A==A}
        assert len(tr)==2**pc(B[A])                       # every trace occurs
        b=pc(B[A]); tot+=sum(comb(b,j)*w(k,j) for j in range(b+1))
    for u in U: assert sum(w(k,pc(u&B[A])) for A in F if u&A==A)<=1
    R=sum(comb(t,j) for j in range(k,t+1))
    assert len(U)>=tot>=R; n+=1
print("ok",n)
