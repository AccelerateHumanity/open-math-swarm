# Independent check of the literal Lean definition `ferrersPolytope d` (at1 convention, ranges as written):
# brute-force vertices, face lattice from vertex/constraint incidences, f-vector against Table 4 of the paper,
# and lattice isomorphism with the product of d-2 triangles. d = 3, 4, 5. Also the integer points for d = 3.
import itertools, sympy
from fractions import Fraction as Fr
from collections import Counter
def cons(d):
    k=d-2; N=2*k+1
    def X(j):  # at1 p.1 j as a coefficient vector
        r=[0]*(N+1)
        if 1<=j<=k: r[j-1]=1
        return r
    def Y(j):
        r=[0]*(N+1)
        if 1<=j<=k: r[k+j-1]=1
        return r
    add=lambda a,b,s=1:[p+s*q for p,q in zip(a,b)]
    C=[add(X(j),X(j+1),-1) for j in range(1,d-2)]+[add(Y(j),Y(j+1),-1) for j in range(1,d-2)]
    C+=[X(j) for j in range(1,d-1)]+[Y(j) for j in range(1,d-1)]
    for j in range(1,d-1):
        r=[0]*(N+1); r[2*k]=j; r[N]=j*(d-1-j)
        for i in range(0,j-1): r=add(r,X(d-2-i))
        for i in range(1,j+1): r=add(r,Y(i),-1)
        C.append(r)
    e=[0]*(N+1); e[2*k]=-(d-1)
    for i in range(1,d-1): e=add(add(e,Y(i)),X(i),-1)
    return N,C,e
def solve(M,n):
    A=[list(map(Fr,m[:n]))+[Fr(-m[n])] for m in M]; p=0
    for c in range(n):
        q=next((i for i in range(p,len(A)) if A[i][c]),None)
        if q is None: return None
        A[p],A[q]=A[q],A[p]; v=A[p][c]; A[p]=[t/v for t in A[p]]
        for i in range(len(A)):
            if i!=p and A[i][c]:
                f=A[i][c]; A[i]=[s-f*t for s,t in zip(A[i],A[p])]
        p+=1
    return tuple(A[i][n] for i in range(n))
ev=lambda c,p:sum(a*b for a,b in zip(c,p))+c[-1]
def rank(P):
    return -1 if not P else sympy.Matrix([[a-b for a,b in zip(p,P[0])] for p in P]).rank()
def lattice(V,C):
    inc=[frozenset(v for v in range(len(V)) if ev(c,V[v])==0) for c in C]
    F={frozenset(range(len(V)))}; todo=list(F)
    while todo:
        f=todo.pop()
        for i in inc:
            g=f&i
            if g not in F: F.add(g); todo.append(g)
    return F|{frozenset()}
T={3:(3,3,1),4:(9,18,15,6,1),5:(27,81,108,81,36,9,1)}
for d in (3,4,5):
    N,C,e=cons(d); k=d-2
    V=set()
    for c in itertools.combinations(C,N-1):
        p=solve(list(c)+[e],N)
        if p and all(ev(x,p)>=0 for x in C): V.add(p)
    V=sorted(V); F=lattice(V,C)
    dim={f:rank([V[v] for v in sorted(f)]) for f in F}
    fv=Counter(dim.values()); assert tuple(fv[i] for i in range(N))==T[d] and fv[-1]==1
    # label each vertex by which slack of each row (u_i,v_i,w_i) is positive; faces must become products of nonempty subsets
    def lab(p):
        x=lambda j:p[j-1] if 1<=j<=k else 0
        y=lambda j:p[k+j-1] if 1<=j<=k else 0
        w=C[-k:]; L=[]
        for i in range(1,k+1):
            s=(x(k+1-i)-x(k+2-i),y(i)-y(i+1),ev(w[i-1],p)); S=[t for t in range(3) if s[t]>0]; assert len(S)==1; L.append(S[0])
        return tuple(L)
    L=[lab(p) for p in V]; assert len(set(L))==3**k
    G={frozenset(L[v] for v in f):dim[f] for f in F}
    sub=[s for r in (1,2,3) for s in itertools.combinations(range(3),r)]
    H={frozenset(itertools.product(*ch)):sum(map(len,ch))-k for ch in itertools.product(sub,repeat=k)}; H[frozenset()]=-1
    assert G==H
    print(d,len(V),T[d],"face lattice and dimensions = product of",k,"triangles")
N,C,e=cons(3)
print([p for p in itertools.product(range(-3,4),repeat=3) if ev(e,p)==0 and all(ev(c,p)>=0 for c in C)])
