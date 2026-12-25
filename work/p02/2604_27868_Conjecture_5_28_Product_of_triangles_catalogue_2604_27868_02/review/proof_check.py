# Independent recheck (exact arithmetic), P_d written directly from Definition 5.11 with z kept as a coordinate.
# A. vertices by brute force over all bases of the non-redundant inequalities (redundant x_j,y_j>=0 included for d<=5)
# B. full face lattice from vertex/inequality incidences; bijection with the 7^k faces of (triangle)^k; true affine dimensions
# C. forward and backward maps (tridiagonal solve) on random rational points: membership in P_d and equality of zero patterns
# D. dim Dir = |S|-k for every support S meeting each row
import itertools, random, sys
from fractions import Fraction as F
import sympy
def slk(d,p):
    k=d-2; x=lambda j:p[j-1] if 1<=j<=k else 0; y=lambda j:p[k+j-1] if 1<=j<=k else 0; z=p[2*k]
    A=[x(j)-x(j+1) for j in range(1,d-2)]; B=[y(j)-y(j+1) for j in range(1,d-2)]
    nx=[x(j) for j in range(1,k+1)]; ny=[y(j) for j in range(1,k+1)]
    W=[j*(z+d-1-j)+sum(x(d-2-i) for i in range(0,j-1))-sum(y(i) for i in range(1,j+1)) for j in range(1,k+1)]
    eq=sum(ny)-sum(nx)-z*(d-1)
    # order: non redundant rows (u_i,v_i,w_i), i=1..k ; then redundant
    Ax=A+[x(k)]; By=B+[y(k)]
    rows=[(Ax[k-i],By[i-1],W[i-1]) for i in range(1,k+1)]
    return [t for r in rows for t in r], nx+ny, eq
def solve(M,r,n):
    A=[list(m)+[t] for m,t in zip(M,r)]; p=0
    for c in range(n):
        q=next((i for i in range(p,len(A)) if A[i][c]!=0),None)
        if q is None: return None
        A[p],A[q]=A[q],A[p]; v=A[p][c]; A[p]=[t/v for t in A[p]]
        for i in range(len(A)):
            if i!=p and A[i][c]!=0:
                f=A[i][c]; A[i]=[s-f*t for s,t in zip(A[i],A[p])]
        p+=1
    return tuple(A[i][n] for i in range(n)) if all(a[n]==0 for a in A[p:]) else None
def rank(M):
    A=[list(map(F,m)) for m in M]; p=0
    if not A: return 0
    for c in range(len(A[0])):
        q=next((i for i in range(p,len(A)) if A[i][c]!=0),None)
        if q is None: continue
        A[p],A[q]=A[q],A[p]
        for i in range(p+1,len(A)):
            if A[i][c]!=0:
                f=A[i][c]/A[p][c]; A[i]=[s-f*t for s,t in zip(A[i],A[p])]
        p+=1
        if p==len(A): break
    return p
random.seed(1)
for d in range(3,8):
    k=d-2;n=2*k+1; zero=[F(0)]*n; E=[[F(int(i==j)) for i in range(n)] for j in range(n)]
    f=lambda p:(lambda s:s[0]+s[1]+[s[2]])(slk(d,p))
    c0=f(zero); cols=[[a-b for a,b in zip(f(e),c0)] for e in E]; L=[[c[i] for c in cols] for i in range(len(c0))]
    m=len(c0)-1; use=range(m) if d<=5 else range(3*k)
    V=set()
    for B in itertools.combinations(use,2*k):
        p=solve([L[m]]+[L[i] for i in B],[-c0[m]]+[-c0[i] for i in B],n)
        if p and all(t>=0 for t in f(p)[:m]) : V.add(p)
    V=sorted(V); sup=[frozenset(i for i,t in enumerate(slk(d,p)[0]) if t) for p in V]
    want={frozenset(3*i+c for i,c in enumerate(ch)) for ch in itertools.product(range(3),repeat=k)}
    assert len(V)==3**k and set(sup)==want
    # B
    if d<=6:
        inc=[frozenset(a for a,s in enumerate(sup) if i not in s) for i in range(3*k)]
        faces={frozenset(range(len(V)))}; todo=list(faces)
        while todo:
            G=todo.pop()
            for H in inc:
                K=G&H
                if K not in faces: faces.add(K); todo.append(K)
        faces.discard(frozenset()); assert len(faces)==7**k
        fv={}
        for G in faces:
            S=frozenset().union(*(sup[a] for a in G))
            assert all(S&{3*i,3*i+1,3*i+2} for i in range(k)) and G==frozenset(a for a,s in enumerate(sup) if s<=S)
            g=sorted(G); dim=rank([[a-b for a,b in zip(V[t],V[g[0]])] for t in g[1:]]) if len(g)>1 else 0
            assert dim==len(S)-k; fv[dim]=fv.get(dim,0)+1
            # D
            M=[L[m]]+[L[i] for i in range(3*k) if i not in S]; assert n-rank(M)==len(S)-k
        X=sympy.Symbol('x'); assert [fv[i] for i in range(2*k+1)]==sympy.Poly((3+3*X+X**2)**k,X).all_coeffs()[::-1]
    # C
    for _ in range(200):
        q=[]
        for i in range(k):
            r=[random.choice([0,0,1,2,5,9]) for _ in range(3)]
            if sum(r)==0: r[random.randrange(3)]=1
            q.append([F(a,sum(r)) for a in r])
        M=[[F(2) if i==j else (-q[i][2] if abs(i-j)==1 else F(0)) for j in range(k)] for i in range(k)]
        w=solve(M,[2*q[i][2] for i in range(k)],k); N=[(w[i-1] if i else 0)+(w[i+1] if i<k-1 else 0) for i in range(k)]
        assert all(0<=w[i]<=(i+1)*(k-i) for i in range(k))
        u=[q[i][0]*(2+N[i]) for i in range(k)]; v=[q[i][1]*(2+N[i]) for i in range(k)]
        x=[sum(u[:k-j]) for j in range(k)]; y=[sum(v[j:]) for j in range(k)]; z=(sum(y)-sum(x))/F(k+1)
        s,rd,eq=slk(d,x+y+[z])
        assert eq==0 and min(s+rd)>=0 and s==[t for i in range(k) for t in (u[i],v[i],w[i])]
        assert [[s[3*i]/(2+N[i]),s[3*i+1]/(2+N[i]),2*s[3*i+2]/(2+N[i])] for i in range(k)]==q
    print("d",d,"vertices",len(V),"ok; lattice+dims" if d<=6 else "ok; lattice not computed",flush=True)
