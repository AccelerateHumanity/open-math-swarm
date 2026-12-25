"""Exact sanity checks of the lemmas in writeup.md on all faces of Hanner polytopes of dim <= D.
Polytope = 0/1 slack matrix M (rows = facets, columns = vertices); affine functions = row space.
Also runs the same tests on the stable-set polytope of C4 (2-level, NOT (E)) as a negative control."""
import sys, itertools
import numpy as np
from fractions import Fraction
from scipy.optimize import linprog
rank=lambda A: 0 if 0 in np.shape(A) else np.linalg.matrix_rank(np.array(A,float))
def key(M):  # cheap invariant + refinement (duplicates harmless)
    A=M@M.T; B=M.T@M
    return (M.shape,tuple(sorted(tuple(sorted(r)) for r in A.tolist())),tuple(sorted(tuple(sorted(r)) for r in B.tolist())))
def join(A,B): return np.block([[A,np.zeros((A.shape[0],B.shape[1]),int)],[np.zeros((B.shape[0],A.shape[1]),int),B]])
def prod(A,B): return np.vstack([np.kron(A,np.ones((1,B.shape[1]),int)),np.kron(np.ones((1,A.shape[1]),int),B)])
def fsum(A,B): # Hanner only: facets are pairs
    return np.array([np.concatenate([a,b]) for a in A for b in B])
PT=np.array([[1]]); SEG=np.array([[1,0],[0,1]]); SEG_=SEG
def build(D):
    han={1:{key(SEG):SEG}}; allp={0:{key(PT):('pt',PT)},1:{key(SEG):('join',SEG)}}
    for d in range(2,D+1):
        han[d]={}; allp[d]={}
        for a in range(1,d//2+1):
            for A in han[a].values():
                for B in han[d-a].values():
                    for t,M in (('prod',prod(A,B)),('sum',fsum(A,B))): han[d].setdefault(key(M),M)
        for a in range(1,d//2+1):
            for _,A in allp[a].values():
                for _,B in allp[d-a].values():
                    M=prod(A,B); allp[d].setdefault(key(M),('prod',M))
        for a in range(0,(d-1)//2+1):
            for _,A in allp[a].values():
                for _,B in allp[d-1-a].values():
                    M=join(A,B); allp[d].setdefault(key(M),('join',M))
        for k,M in han[d].items(): allp[d].setdefault(k,('sum',M))
    return allp
def blocks(vecs): # connected components of the linear matroid of the rows
    vecs=np.array(vecs,float); n=len(vecs); 
    if n==0: return 0
    import sympy
    R,piv=sympy.Matrix(vecs.astype(int).T).rref(); R=np.array(R.tolist(),float)
    par=list(range(n))
    def f(x):
        while par[x]!=x: x=par[x]
        return x
    for i,p in enumerate(piv):
        for j in range(n):
            if abs(R[i,j])>1e-9: par[f(j)]=f(p)
    return len({f(x) for x in range(n)})
def faces(M):
    n=M.shape[1]; full=frozenset(range(n)); fac=[frozenset(np.where(r==0)[0]) for r in M]
    S={full}; todo=[full]
    while todo:
        F=todo.pop()
        for G in fac:
            H=F&G
            if H not in S and H: S.add(H); todo.append(H)
    return S,fac
def facet_rows(M,F): # facet functions of the face F restricted to it
    F=sorted(F); r=rank(M[:,F]); out={}
    for row in M:
        z=[v for v in F if row[v]==0]
        if len(z)<len(F) and (rank(M[:,z]) if z else 0)==r-1: out[tuple(row[F])]=1
    return F,np.array(list(out))
def isjoin(M,F):
    if len(F)==1: return False
    _,R=facet_rows(M,F); return blocks(R)>1
def isprod(M,F):
    if len(F)<4: return False
    _,R=facet_rows(M,F)
    # linear parts: subtract value at first vertex
    return blocks(R-R[:,[0]])>1
def check(M,name):
    d=rank(M)-1; S,fac=faces(M); full=frozenset(range(M.shape[1])); bad=[]
    rk={F:rank(M[:,sorted(F)]) for F in S}
    irr=[F for F in S if F!=full and not isjoin(M,F)]
    mx=[X for X in irr if not any(X<Z for Z in irr)]
    cnt=dict(pi=0,star=0,ss=0,S=0)
    for X in mx:
        if d+1-rk[X]<2: continue
        star=set().union(*[G for G in fac if X<=G])-X
        far=full-star-X
        _,R=facet_rows(M,X); Xs=sorted(X); idx=Xs+sorted(star)
        for r in R:
            tgt=np.concatenate([r,np.zeros(len(star))])
            c,res,_,_=np.linalg.lstsq(M[:,idx].T.astype(float),tgt,rcond=None)
            cnt['pi']+=1
            if np.abs(M[:,idx].T@c-tgt).max()>1e-7: bad.append('pi'); continue
            v=c@M
            cnt['star']+=1
            if any(v[w]>1e-7 for w in far): bad.append('star')
    # (**) for centrally symmetric facets B that are not products
    for B in fac:
        if d<3 or isjoin(M,B) or isprod(M,B): continue
        T=full-B; norm=[G for G in fac if G!=B and rk.get(G&B,0)==d-1]
        val={G:np.array([0 if v in G else 1 for v in range(len(full))]) for G in norm}
        for G in norm:
            for L in norm:
                if G==L or not (G&L&B) : continue
                if len({val[L][v] for v in G&B})<2: continue
                if len({val[L][t] for t in T})==2:
                    cnt['ss']+=1
                    if len({val[L][t] for t in T&G})<2: bad.append('ss')
    # (S) disjoint faces are separated (LP), sampled
    rng=np.random.default_rng(0); L=[F for F in S if F!=full]
    for _ in range(25):
        A,C=L[rng.integers(len(L))],L[rng.integers(len(L))]
        if A&C: continue
        cnt['S']+=1
        eq=np.vstack([M[:,sorted(A)].T,M[:,sorted(C)].T]); b=[1]*len(A)+[0]*len(C)
        o=linprog(np.zeros(M.shape[0]),A_ub=np.vstack([M.T,-M.T]),b_ub=[1]*len(full)+[0]*len(full),A_eq=eq,b_eq=b,bounds=(None,None))
        if o.status!=0: bad.append('S')
    return bad,cnt
if __name__=='__main__':
    D=int(sys.argv[1]); P=build(D); tot=None
    for d in range(2,D+1):
        tot={}; b=[]
        for t,M in P[d].values():
            x,c=check(M,t); b+=x
            for k in c: tot[k]=tot.get(k,0)+c[k]
        print('dim',d,'types',len(P[d]),'tests',tot,'failures',{k:b.count(k) for k in set(b)},flush=True)
    V=[(0,0,0,0),(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1),(1,1,0,0),(0,0,1,1)]
    M=np.array([[v[i] for v in V] for i in range(4)]+[[1-v[i]-v[j] for v in V] for i in (0,1) for j in (2,3)])
    print('negative control stab(C4):',check(M,'c4'))
