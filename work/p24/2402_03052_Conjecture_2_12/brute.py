"""Definition-level check, independent of triples.cpp: W as permutations of its roots, reflection length by
BFS, NC = {pi : l(pi)+l(pi^-1 c)=n}, W_pi generated from V^pi (reflections fixing V^pi, exact rank test).
Checks P ∩ QR = (P∩Q)(P∩R) for ALL triples of noncrossing parabolics (equivalent to the Helly property),
and, as a negative control, for triples of arbitrary corank-1 parabolics."""
import sys, itertools
import sympy as sp
C={'A3':[[2,-1,0],[-1,2,-1],[0,-1,2]],'B3':[[2,-1,0],[-1,2,-2],[0,-1,2]],
 'A4':[[2,-1,0,0],[-1,2,-1,0],[0,-1,2,-1],[0,0,-1,2]],
 'D4':[[2,-1,0,0],[-1,2,-1,-1],[0,-1,2,0],[0,-1,0,2]]}
def run(name):
    A=C[name]; n=len(A)
    def s(i,v):  # root coordinates; <v,alpha_i^vee>=sum v_j A[j][i]
        k=sum(v[j]*A[j][i] for j in range(n)); u=list(v); u[i]-=k; return tuple(u)
    simp=[tuple(int(i==j) for j in range(n)) for i in range(n)]
    roots=list(simp)
    for r in roots:
        for i in range(n):
            q=s(i,r)
            if q not in roots: roots.append(q)
    ix={r:i for i,r in enumerate(roots)}
    gens=[tuple(ix[s(i,r)] for r in roots) for i in range(n)]
    mul=lambda a,b: tuple(a[x] for x in b)
    def inv(a):
        o=[0]*len(a)
        for i,x in enumerate(a): o[x]=i
        return tuple(o)
    e=tuple(range(len(roots))); W=[e]; seen={e}
    for w in W:
        for g in gens:
            x=mul(g,w)
            if x not in seen: seen.add(x); W.append(x)
    T={mul(mul(w,g),inv(w)) for w in W for g in gens}
    L={e:0}; fr=[e]
    while fr:
        nx=[]
        for w in fr:
            for t in T:
                x=mul(t,w)
                if x not in L: L[x]=L[w]+1; nx.append(x)
        fr=nx
    c=e
    for g in gens: c=mul(c,g)
    mat=lambda w: sp.Matrix(n,n,lambda i,j: roots[w[j]][i])
    M={w:mat(w)-sp.eye(n) for w in W}
    def para(p):
        N=M[p].nullspace()
        if not N: return frozenset(W)
        K=sp.Matrix.hstack(*N)
        return frozenset(w for w in W if (M[w]*K).is_zero_matrix)
    NC=[p for p in W if L[p]+L[mul(inv(p),c)]==n]
    PS=[para(p) for p in NC]; assert len(set(PS))==len(NC)
    def bad(Ps):
        b=0
        for Q,R in itertools.product(Ps,repeat=2):
            QR={mul(q,r) for q in Q for r in R}
            for P in Ps:
                I=P&Q; J=P&R; K=I&J
                if len(P&QR)*len(K)!=len(I)*len(J): b+=1
        return b
    allc={para(w) for w in W if L[w]==n-1}
    print(name,'|W|',len(W),'|NC|',len(NC),'bad NC triples',bad(PS),'| corank-1 parabolics',len(allc),'bad triples among all of them',bad(list(allc)),flush=True)
for x in sys.argv[1:]: run(x)
