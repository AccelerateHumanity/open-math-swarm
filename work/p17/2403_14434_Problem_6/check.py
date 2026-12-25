"""Exact integer checks for n=2,3 of the identities used in the write-up."""
import random, itertools
from fractions import Fraction
random.seed(1)
def mul(A,B): return [[sum(a*b for a,b in zip(r,c)) for c in zip(*B)] for r in A]
def add(A,B): return [[a+b for a,b in zip(r,s)] for r,s in zip(A,B)]
def sc(t,A): return [[t*a for a in r] for r in A]
def rnd(n): return [[random.randint(-3,3) for _ in range(n)] for _ in range(n)]
def tr(A): return sum(A[i][i] for i in range(len(A)))
def capelli(y,z):
    # sum over permutations, by dynamic programming over subsets (sign = parity of inversions)
    N=len(y); n=len(z[0]); T={0:z[0]}
    for k in range(N):
        U={}
        for S,M in T.items():
            for j in range(N):
                if S>>j&1: continue
                s=-1 if bin(S>>(j+1)).count('1')%2 else 1
                W=sc(s,mul(mul(M,y[j]),z[k+1])); K=S|1<<j
                U[K]=add(U[K],W) if K in U else W
        T=U
    return T[(1<<N)-1]
def D(g,X,k):
    P=X
    for _ in range(k-1): P=mul(P,X)
    def h(y,z):
        R=None
        for j in range(len(y)):
            v=g(y[:j]+[mul(P,y[j])]+y[j+1:],z); R=v if R is None else add(R,v)
        return R
    return h
for n in (2,3):
    nz=0
    for _ in range(20 if n==2 else 2):
        X=rnd(n); y=[rnd(n) for _ in range(n*n)]; z=[rnd(n) for _ in range(n*n+1)]
        f=capelli(y,z); nz+=any(map(any,f)); P=X; p=[]
        for k in range(1,n+1):
            p.append(tr(P)); assert D(capelli,X,k)(y,z)==sc(n*p[-1],f); P=mul(P,X)
        # composition of two operators
        assert D(D(capelli,X,1),X,2)(y,z)==sc(n*n*p[0]*p[1],f)
    # Capelli at matrix units gives e_11
    E=lambda a,b:[[int((i,j)==(a,b)) for j in range(n)] for i in range(n)]
    u=list(itertools.product(range(n),repeat=2))
    z=[E(0,u[0][0])]+[E(u[k][1],u[k+1][0]) for k in range(n*n-1)]+[E(u[-1][1],0)]
    assert capelli([E(*q) for q in u],z)==E(0,0)
    # Q = XYX^2 - X^2YX vanishes for X = t e_ii and for scalars, not for diag(1,2,..),J
    q=lambda X,Y: add(mul(mul(X,Y),mul(X,X)),sc(-1,mul(mul(mul(X,X),Y),X)))
    Y=rnd(n); t=Fraction(7,3)
    assert not any(map(any,q(sc(t,E(0,0)),Y)))
    assert any(map(any,q([[(1 if i==0 else 2)*(i==j) for j in range(n)] for i in range(n)],[[1]*n]*n)))
    print("n =",n,"all identities hold; nonzero Capelli samples:",nz)
