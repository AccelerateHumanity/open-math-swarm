"""Independent recheck (does not import verify.py). Vertices are integers in base 3, digit 0 = Lean coordinate 0
(most significant).  Uses explicit Laplacian matrices for n<=3 and Fractions/integers throughout."""
import itertools, random
def verts(n): return list(itertools.product((0,1,2),repeat=n))
def ham(x,y): return sum(a!=b for a,b in zip(x,y))
class UF:
    def __init__(s,X): s.p={x:x for x in X}
    def f(s,x):
        while s.p[x]!=x: s.p[x]=s.p[s.p[x]]; x=s.p[x]
        return x
    def u(s,a,b): s.p[s.f(a)]=s.f(b)
def domains(f,n):
    """component sizes (positive, negative) by union-find over the lines of H(n,3)"""
    U=UF(f)
    for x in f:
        for i in range(n):
            for d in (1,2):
                y=x[:i]+((x[i]+d)%3,)+x[i+1:]
                if f[x]*f[y]>0: U.u(x,y)
    r={}
    for x in f:
        if f[x]: r.setdefault((f[x]<0,U.f(x)),[]).append(x)
    return sorted(len(c) for k,c in r.items() if not k[0]), sorted(len(c) for k,c in r.items() if k[0])
def eig(f,n):
    if n<=4:   # straight from the definition: all y at Hamming distance 1
        ok=all(3*n*f[x]==sum(f[x]-f[y] for y in f if ham(x,y)==1) for x in f)
    else:
        ok=all(3*n*f[x]==sum(f[x]-f[x[:i]+((x[i]+d)%3,)+x[i+1:]] for i in range(n) for d in (1,2)) for x in f)
    return ok and any(f.values())
def T(i,x): return x[:i]+((x[i]+1)%3,)+x[i+1:]
def adj(x):
    return [x[:i]+((x[i]+d)%3,)+x[i+1:] for i in range(len(x)) for d in (1,2)]
def good(f,v,z,i,n):
    p,q=domains(f,n)
    lines=all(f[x]+f[T(j,x)]+f[T(j,T(j,x))]==0 for x in f for j in range(n))
    return (lines and all(f.values()) and f[v]<0 and all(f[y]>0 for y in adj(v)) and len(p)==1 and len(q)==2
            and q[0]==1 and f[z]<0 and f[T(i,z)]<0)
B=[[-4,1,3],[1,1,-2],[3,-2,-1]]           # `base` in solution.lean
f={(a,b):B[a][b] for a in range(3) for b in range(3)}; v=(0,0); z=(2,1); i=1
for n in range(2,9):
    assert good(f,v,z,i,n) and eig(f,n)
    print(n,domains(f,n))
    K=1+max(abs(f[T(i,x)])//abs(f[x]) for x in f)     # eps=1/K, F scaled by K; Lean puts the new coordinate first
    g={}
    for x in f:
        t=f[T(i,x)]; assert abs(t)<K*abs(f[x])
        g[(0,)+x]=K*f[x]; g[(1,)+x]=-K*f[x]-t; g[(2,)+x]=t
    f,v,z,i=g,(0,)+v,(0,)+z,i+1
w=[-16,15,1,4,-7,3,12,-8,-4,4,-5,1,4,-2,-2,-8,7,1,12,-10,-2,-8,9,-1,-4,1,3]
W=dict(zip(verts(3),w)); assert eig(W,3); print("printed n=3 witness",domains(W,3))
# the paper-independent facts: dimension/line-sum equivalence for n=1,2,3 by rank
import sympy as sp
for n in (1,2,3):
    V=verts(n); L=sp.Matrix(len(V),len(V),lambda a,b:(2*n if a==b else (-1 if ham(V[a],V[b])==1 else 0))-(3*n if a==b else 0))
    from sympy.polys.matrices import DomainMatrix
    print("n",n,"dim of eigenspace 3n:",len(V)-DomainMatrix.from_Matrix(L).to_field().rank(),"expected 2^n =",2**n)
# lower bound: exhaustive n=2 on a grid (zeros included), random n=3,4
def tens(co,n):
    r={}
    for x in verts(n):
        s=0
        for S,c in zip(itertools.product((0,1),repeat=n),co):
            p=c
            for a,b in zip(x,S): p*=((1,0,-1) if b==0 else (0,1,-1))[a]
            s+=p
        r[x]=s
    return r
from collections import Counter
C=Counter()
for co in itertools.product(range(-6,7),repeat=4):
    if any(co):
        a,b=domains(tens(co,2),2); C[len(a)+len(b)]+=1
print("n=2 grid SND histogram",sorted(C.items())); assert min(C)==3
random.seed(1)
for n,N in((3,20000),(4,1500)):
    C=Counter()
    for _ in range(N):
        h=tens([random.randint(-9,9) for _ in range(2**n)],n)
        if any(h.values()):
            a,b=domains(h,n); C[len(a)+len(b)]+=1
            M=max(map(abs,h.values())); m=next(x for x in h if abs(h[x])==M)
            assert all(h[y]*h[m]<=0 for y in adj(m))
    print("n=%d random SND histogram"%n,sorted(C.items())); assert min(C)>=3
# the paper's Figure 4, read off the PDF page (front, middle, back layer), under the same conventions
A=[[-1,2,-1],[-3,1,2],[4,-3,-1]]
g2={(a,b):A[a][b] for a in range(3) for b in range(3)}
G=[[[2,-3,1],[-1,4,-3],[-1,-1,2]],[[-3,-8,11],[4,4,-8],[-1,4,-3]],[[1,11,-12],[-3,-8,11],[2,-3,1]]]
g3={x:G[x[0]][x[1]][x[2]] for x in verts(3)}
print("Figure 4:",eig(g2,2),domains(g2,2),eig(g3,3),domains(g3,3))
