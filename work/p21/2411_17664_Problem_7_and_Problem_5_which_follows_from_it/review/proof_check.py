"""Independent exact finite checks for the proof (PROOF review). Finite sections only: a sanity
check of the algebra and of the matrices, not a replacement for the infinite-dimensional argument."""
from fractions import Fraction as Fr
import random
import sympy as sp
random.seed(1)
# 1. The four-block graph is exactly its own annihilator under {a,t}-{b,x}, {a,x}=[a2,x0]+[a3,x1]+[a0,x2]+[a1,x3].
def symm(n):
    M=sp.zeros(n)
    for i in range(n):
        for j in range(i,n): M[i,j]=M[j,i]=random.randint(-5,5)
    return M
n=3
for trial in range(5):
    A,B=symm(n),symm(n)
    while True:
        D,E=symm(n),symm(n)
        if D.det()!=0 and E.det()!=0: break
    Z,I=sp.zeros(n),sp.eye(n)
    # columns: parameters p,q,r,s
    X=sp.Matrix(sp.BlockMatrix([[Z,Z,I,Z],[Z,Z,-B,E],[D,Z,Z,Z],[Z,I,Z,Z]]))
    T=sp.Matrix(sp.BlockMatrix([[I,Z,Z,Z],[Z,D,Z,Z],[Z,Z,A,B],[Z,Z,Z,I]]))
    P=sp.Matrix(sp.BlockMatrix([[Z,Z,I,Z],[Z,Z,Z,I],[I,Z,Z,Z],[Z,I,Z,Z]]))
    G=X.col_join(T)
    form=X.T*P*T-T.T*P*X
    assert form==sp.zeros(4*n) and G.rank()==4*n and X.rank()==4*n   # isotropic, half dimension, single valued
print("1 ok: graph is maximal isotropic for the C-form (random symmetric blocks)")
# 2. tree matrices: unique parent/type, children larger, row structure, tail bound
def pair(a,b): return b*b+a if a<b else a*a+a+b      # Mathlib Nat.pair
N=400; par={}
for j in range(N):
    for k in range(N):
        w=pair(j,k)+1
        if w<N:
            assert w not in par and w>j; par[w]=(j,k%2)
assert set(par)==set(range(1,N))
print("2 ok: every w in 1..%d has exactly one (parent,type), parent<w"%(N-1))
W=60
def M(t,i,j): return (Fr(1,4**i) if par.get(i)==(j,t) else 0)+(Fr(1,4**j) if par.get(j)==(i,t) else 0)
x=[Fr(random.randint(-9,9),(i+1)) for i in range(N)]; y=[Fr(random.randint(-9,9),(i+1)) for i in range(N)]
for w in range(1,W):
    v,t=par[w]
    z=sum(M(t,w,j)*x[j]+M(1-t,w,j)*y[j] for j in range(N))*4**w
    S=max(max(abs(a) for a in x[w+1:]),max(abs(a) for a in y[w+1:]))
    assert abs(x[v])<=abs(z)+2*S and abs(z-x[v])<=2*S
print("2 ok: |x_v| <= |z_w| + 2 S_w on random data")
# 3. path Laplacian: symmetry, entry bound, flux identity, ||y||<=2||z||, sum 16^-k z_k=0 for finite y
b=lambda k:Fr(1,8*4**k)
def L(i,j):
    if i==j: return b(i)+(b(i-1) if i else 0)
    return -b(min(i,j)) if abs(i-j)==1 else Fr(0)
for i in range(40):
    for j in range(40): assert L(i,j)==L(j,i) and abs(L(i,j))<=Fr(1,2**(i+j))
for trial in range(300):
    m=random.randint(1,12); Y=[Fr(random.randint(-9,9),random.randint(1,9)*random.choice([1,4**i])) for i in range(m)]+[Fr(0)]*3
    zz=[16**k*sum(L(k,j)*Y[j] for j in range(len(Y))) for k in range(m+1)]
    for k in range(m+1):
        assert sum(zz[i]/16**i for i in range(k+1))==b(k)*(Y[k]-Y[k+1])
    assert sum(zz[i]/16**i for i in range(m+1))==0
    assert sum(a*a for a in Y)<=4*sum(a*a for a in zz)
print("3 ok: Laplacian identities and bound (finitely supported y)")
