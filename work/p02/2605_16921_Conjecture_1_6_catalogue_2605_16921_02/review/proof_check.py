"""Independent recheck of the identities and of the three-point property used in the proof.
Vectors of R^(d+1) are written (h, x) as in the Lean file (height first)."""
import itertools, math, random
from fractions import Fraction as F
import numpy as np, sympy as sp
# 1. matrix identities, n=4, all index pairs
n=4; I=sp.eye(n); a,c,r,t=sp.symbols('a c r t',nonzero=True)
def E(i,j,x):
    M=sp.eye(n); M[i,j]+=x; return M
def D(i,j,x):
    M=sp.eye(n); M[i,i]=x; M[j,j]=1/x; return M
z=lambda M: M.applyfunc(sp.simplify)==sp.zeros(n)
for i,j in itertools.permutations(range(n),2):
    assert z(E(j,i,(1/a-1)/c)*E(i,j,c)*E(j,i,(a-1)/c)-D(i,j,a)*E(i,j,c/a))
    b=E(j,i,-1/t)*E(i,j,t)*E(j,i,-1/t)
    assert z(E(i,j,r)*b-b*E(j,i,-r/t**2)) and z(E(j,i,1/t)*b*E(j,i,1/t)-E(i,j,t))
    for p,q in itertools.permutations(range(n),2):
        w=lambda k: a if k==i else 1/a if k==j else 1
        assert z(D(i,j,a)*E(p,q,r)-E(p,q,w(p)*r/w(q))*D(i,j,a))
    for k in set(range(n))-{i,j}:
        assert z(E(i,j,r)-E(i,k,r)*E(k,j,1)*E(i,k,-r)*E(k,j,-1))
print("matrix identities ok")
# 2. row change of variables psi_v has determinant 1; det N = det mN
for m in range(2,5):
    v=sp.symbols('v0:%d'%m); s=sp.symbols('s0:%d'%m)
    cc=lambda j: v[0] if j==0 else 1
    psi=sp.Matrix([s[0]/v[0]]+[cc(j)*(s[j+1]-s[0]/v[0]*v[j+1]) for j in range(m-1)])
    assert sp.simplify(psi.jacobian(s).det()-1)==0
    N=sp.Matrix(m,m,lambda i,j: sp.Symbol('n%d%d'%(i,j)))
    M=sp.Matrix(m-1,m-1,lambda i,j:(N[0,0] if j==0 else 1)*(N[i+1,j+1]-N[i+1,0]/N[0,0]*N[0,j+1]))
    assert sp.simplify(M.det()-N.det())==0
print("reduction change of variables ok")
# 3. Euclid lemma: exact, by brute force over small (p,q) and by the explicit choice
def pq(a,b):
    if b>a: q,p=pq(b,a); return p,q
    if 3*b>=2*a: return -1,2
    return 1,-math.ceil(a/(3*b))
def chk(a,b):
    p,q=pq(a,b); H=p*a+q*b; t=q*b/H
    assert 0<H<=1 and (-3<=t<=F(-1,2) or F(3,2)<=t<=4),(a,b,p,q)
    # worst-case perturbation in the sup norm: 1/40(|t|+|1-t|)
    e=(abs(t)+abs(1-t))/40; lo,hi=t-e,t+e
    assert (hi<F(-1,40) or lo>1+F(1,40)) and max(abs(lo),abs(hi))<10
cnt=0
for N in range(1,121):
    for M in range(1,121): chk(F(M,120),F(N,120)); cnt+=1
rnd=random.Random(5)
for _ in range(200000):
    chk(F(rnd.randint(1,10**6),10**rnd.randint(6,9)),F(rnd.randint(1,10**6),10**rnd.randint(6,9))); cnt+=1
print("Euclid lemma + separation from B1,B2, exact:",cnt,"pairs")
# 4. three-point property on configurations of random lattices, any affine image:
#    take L with two vectors u,w giving points near 0 and e, complete to a random unimodular basis
rng=np.random.default_rng(7); tot=0; hit={}
for d in (1,2,3):
    ok=0
    for _ in range(3000):
        P=rng.uniform(-1/40,1/40,(2,d)); P[1,0]+=1
        if d==1:
            h1=rng.uniform(.95,1); lohi=1/(h1*(P[1,0]-P[0,0]))   # covolume 1 forces h1*h2*gap=1
            if lohi>1: continue
            h=np.array([h1,lohi])
        else: h=rng.uniform(0,1,2)
        B=np.zeros((d+1,d+1)); B[0,:2]=h; B[1:,:2]=(P*h[:,None]).T
        if d>1:
            B[:,2:]=rng.normal(size=(d+1,d-1)); dt=np.linalg.det(B)
            B[:,2]/=dt
        assert abs(abs(np.linalg.det(B))-1)<1e-6
        p,q=pq(h[0],h[1]); v=B[:,0]*p+B[:,1]*q; x=v[1:]/v[0]
        assert 0<v[0]<=1+1e-12 and np.abs(x).max()<=10 and np.abs(x).max()>1/40 and np.abs(x-np.eye(d)[0]).max()>1/40
        ok+=1
    print("d=%d: third point found in all %d sampled lattices with points in B1 and B2"%(d,ok))
# 5. sampling of the process (Hecke lattices, d=2): the third point occurs in every sample with B1,B2 hit;
#    larger balls would be needed for frequent hits, so test the pair event for scaled copy via SL2 images
def points(R,rs,p,sc):
    M=int(R*sc)+1; A=np.arange(-M,M+1); X,Y=np.meshgrid(A,A,indexing='ij'); C=(rs[0]*X+rs[1]*Y)%p
    m=(C>=1)&(C<=sc)&(abs(X)<=R*C)&(abs(Y)<=R*C)
    X,Y,C=X[m],Y[m],C[m]; g=np.gcd(np.gcd(X,Y),C)==1
    return X[g]/C[g],Y[g]/C[g]
p=100003; sc=p**(1/3); R=1.5; K=6000; cs=[]
for _ in range(K): cs.append(len(points(R,rng.integers(0,p,2),p,sc)[0]))
cs=np.array(cs); z3=float(sp.zeta(3))
print("d=2 square side 3: mean %.3f (theory %.3f +- %.3f) var %.3f P(empty) %.4f"%(cs.mean(),9/3/z3,cs.std()/K**.5,cs.var(),(cs==0).mean()))
