"""Independent check for truncated simplex C={x>=0, l<=sum x<=1}.
(1) f_n,h_n by brute force over 0/1 matrices, n<=4.
(2) exact max|det| over functionals of width<=1 on C (n=3), via vertices of the
    polytope {u: |u.(p-q)|<=1 for all vertex pairs}; multilinear convex => max at vertices.
(3) volume of C by exact simplex decomposition/hull-free formula check (Monte Carlo sanity).
(4) step-1 inequality tested on random data."""
import itertools, random
from fractions import Fraction as F
def det(M):
    n=len(M)
    if n==1: return M[0][0]
    return sum((-1)**j*M[0][j]*det([r[:j]+r[j+1:] for r in M[1:]]) for j in range(n) if M[0][j]!=0)
def fh(n):
    rows=[list(r) for r in itertools.product([0,1],repeat=n)]; one=[1]*n
    f=max(abs(det(list(c))) for c in itertools.combinations(rows,n))
    h=max(abs(det([one]+list(c))) for c in itertools.combinations(rows,n-1))
    return f,h
for n in range(2,5): print("n",n,"f,h =",fh(n),flush=True)
def cross(a,b): return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def maxdet3(P):
    D={tuple(a-b for a,b in zip(p,q)) for p in P for q in P if p!=q}; D=list(D)
    V=set()
    for a,b,c in itertools.combinations(D,3):
        d=dot(a,cross(b,c))
        if d==0: continue
        s=[x+y+z for x,y,z in zip(cross(b,c),cross(c,a),cross(a,b))]
        u=tuple(x/d for x in s)
        if all(dot(u,e)<=1 for e in D): V.add(u)
    assert all(tuple(-x for x in v) in V for v in V)
    H=[v for v in V if v>tuple(-x for x in v)]
    return max(abs(dot(a,cross(b,c))) for a,b,c in itertools.combinations(H,3)),len(V)
for l in (F(0),F(1,3),F(1,2),F(3,5)):
    P=[tuple(t*F(i==j) for i in range(3)) for j in range(3) for t in ((F(1),l) if l else (F(1),))]
    if l==0: P.append((F(0),)*3)
    m,k=maxdet3(P); vol=(1-l**3)/6
    print("n 3 l",l,"width-polytope vertices",k,"max det",m,"vol",vol,"ratio",1/(m*vol),flush=True)
# paper-independent volume: exact count of lattice cells -> Monte Carlo
random.seed(1); N=10**6
print("MC vol l=1/2:",sum(.5<=random.random()+random.random()+random.random()<=1 for _ in range(N))/N,"exact",7/48)
bad=0
for _ in range(200000):
    n=random.randint(1,5); g=[random.uniform(-1,1) for _ in range(n)]
    Fv=max(sum(x for x in g if x>0),-sum(x for x in g if x<0))
    l=1-abs(sum(g))/Fv
    u=[random.uniform(-1,2) for _ in range(n)]
    w=max(max(u[j]-u[k],u[j]-l*u[k],l*u[j]-u[k]) for j in range(n) for k in range(n))
    if w>0: u=[x/w for x in u]
    else: continue
    bad+=abs(dot(u,g))>Fv+1e-9
print("step-1 violations",bad)
