"""Independent recomputation for the PROOF review (does not import verify.py).
A: S_5 characters as traces on R[S_5]c_nu (Young symmetrizers), sums over pi(i)>=i-1, and the VN / c^2=kappa c facts.
B: E^{(5)} of (1^5) built literally from the definition: F(x,y) on x-monomials, solved against the Kostka matrix.
C: exact Hessian of d_1^3 N(E) for N=14,15, inertia by exact LDL^T.
"""
import itertools as it
from fractions import Fraction as Fr
from collections import Counter, defaultdict
from functools import lru_cache
n=5
S=list(it.permutations(range(n)))
mul=lambda p,q:tuple(p[q[i]] for i in range(n))
def inv(p):
    r=[0]*n
    for i,a in enumerate(p): r[a]=i
    return tuple(r)
sgn=lambda p:(-1)**sum(p[a]>p[b] for a in range(n) for b in range(a+1,n))
def parts(n,m=None):
    m=n if m is None else m
    if n==0: yield(); return
    for k in range(min(n,m),0,-1):
        for p in parts(n-k,k): yield (k,)+p
P=list(parts(n))
@lru_cache(None)
def K(nu,mu):   # remove horizontal strips
    if not mu: return int(sum(nu)==0)
    t=0; k=mu[-1]; nu=tuple(nu)
    def rec(i,left,cur):
        nonlocal t
        if i==len(nu):
            if left==0: t+=K(tuple(cur),mu[:-1])
            return
        lo=nu[i+1] if i+1<len(nu) else 0
        for r in range(min(left,nu[i]-lo)+1): rec(i+1,left-r,cur+[nu[i]-r])
    rec(0,k,[]); return t
hess=[p for p in S if all(p[i]>=i-1 for i in range(n))]
assert len(hess)==16
chi={}; I={}
for nu in P:
    box=[(i,j) for i,r in enumerate(nu) for j in range(r)]
    R=[p for p in S if all(box[p[k]][0]==box[k][0] for k in range(n))]
    Q=[q for q in S if all(box[q[k]][1]==box[k][1] for k in range(n))]
    c=Counter()
    for p in R:
        for q in Q: c[mul(p,q)]+=sgn(q)
    c2=Counter()
    for a,u in c.items():
        for b,v in c.items(): c2[mul(a,b)]+=u*v
    kap=c2[tuple(range(n))]
    assert all(c2[g]==kap*c[g] for g in S)
    for pi in S:
        t=sum(c[mul(mul(inv(h),inv(pi)),h)] for h in S); assert t%kap==0; chi[nu,pi]=t//kap
    I[nu]=sum(chi[nu,p] for p in hess)
    print(nu,"kappa",kap,"dim",chi[nu,tuple(range(n))],"I",I[nu])
for a in P:
    for b in P: assert sum(chi[a,p]*chi[b,p] for p in S)==120*(a==b)
# B: F as sum over (x-type tau of h-product) and nu; coefficient of x^mu in h_tau is Kostka-convolved
def hcoef(tau,mu): # coefficient of x^mu in prod h_tau_i
    if not tau: return int(not any(mu))
    return sum(hcoef(tau[1:],tuple(m-a for m,a in zip(mu,v))) for v in it.product(*[range(m+1) for m in mu]) if sum(v)==tau[0])
F=defaultdict(int)   # F[mu][nu] coefficient of x^mu s_nu(y)
for pi in S:
    e=[1-i+pi[i] for i in range(n)]
    if min(e)<0: continue
    e=tuple(sorted((x for x in e if x),reverse=True))
    for mu in P:
        h=hcoef(e,mu)
        for nu in P: F[mu,nu]+=h*chi[nu,pi]
# E^theta: sum_theta E^theta K(theta,mu)=F[mu]; triangular solve, P listed in decreasing lex order
E={}
for mu in P:
    row={nu:F[mu,nu] for nu in P}
    for th in P:
        if th==mu: break
        for nu in P: row[nu]-=K(th,mu)*E[th][nu]
    E[mu]=row
assert E[(5,)]==I
co={mu:sum(K(nu,mu)*E[(5,)][nu] for nu in P) for mu in P}
print("monomial coefficients of E^(5):",co)
# C
def inertia(M):
    M=[[Fr(x) for x in r] for r in M]; pos=neg=0
    while M:
        m=len(M); k=next((i for i in range(m) if M[i][i]!=0),None)
        if k is None:
            z=next(((i,j) for i in range(m) for j in range(m) if M[i][j]),None)
            if z is None: break
            i,j=z   # congruence making a diagonal entry nonzero
            for t in range(m): M[i][t]+=M[j][t]
            for t in range(m): M[t][i]+=M[t][j]
            continue
        d=M[k][k]; pos+=d>0; neg+=d<0
        M=[[M[i][j]-M[i][k]*M[k][j]/d for j in range(m) if j!=k] for i in range(m) if i!=k]
    return pos,neg
for N in (14,15):
    H=[[co[tuple(sorted(filter(None,[3*(v==0)+(v==i)+(v==j) for v in range(N)]),reverse=True))] for j in range(N)] for i in range(N)]
    w=lambda a,b:[a]+[b]*(N-1)
    q=lambda v:sum(v[i]*H[i][j]*v[j] for i in range(N) for j in range(N))
    print("N",N,"A,B,C,D",H[0][0],H[0][1],H[1][1],H[1][2],"inertia",inertia(H),"q coeffs",q(w(1,0)),q(w(1,1))-q(w(1,0))-q(w(0,1)),q(w(0,1)))
