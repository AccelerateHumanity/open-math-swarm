"""Exhaustive classification of polytopes with property (E) (= equality in (1)) in dimension d<=DMAX.
Uses the theorem in writeup.md: (E) => 2-level, faces inherit (E).  P = conv(B x 0 u T x 1), B a facet."""
import sys, itertools, math, time
import numpy as np
from scipy.spatial import ConvexHull
from scipy.optimize import linprog
import igraph
def reduce(V):
    V=np.array(V,float); W=V-V[0]
    if len(V)==1: return np.zeros((1,0))
    # coordinates in a basis of difference vectors (affine isomorphism)
    b=[]
    for w in W:
        if np.linalg.matrix_rank(np.array(b+[w]),tol=1e-7)>len(b): b.append(w)
    X=np.linalg.lstsq(np.array(b).T,W.T,rcond=None)[0].T
    return X
def slack(V):
    """normalised facet functions (rows a,c with a.x+c, 0 on the facet, max 1) and values; None if not 2-level"""
    V=np.array(V,float); d=V.shape[1]
    if d==1:
        lo,hi=V.min(),V.max(); A=np.array([[1/(hi-lo),-lo/(hi-lo)],[-1/(hi-lo),hi/(hi-lo)]])
    else:
        eq=ConvexHull(V).equations; vals=-(eq[:,:-1]@V.T+eq[:,-1:]); m=vals.max(axis=1)
        A=-eq/m[:,None]
    S=A[:,:-1]@V.T+A[:,-1:]
    A=A[np.unique(np.round(S,6),axis=0,return_index=True)[1]]
    S=A[:,:-1]@V.T+A[:,-1:]
    if np.abs(S-np.round(S)).max()>1e-6: return None
    return A,np.round(S).astype(int)
def canon(S):
    f,v=S.shape
    if f==0: return ('pt',)
    ed=[(i,f+j) for i in range(f) for j in range(v) if S[i,j]==0]
    q=igraph.Graph(f+v,ed).canonical_permutation(color=[0]*f+[1]*v)
    p=[0]*(f+v)
    for i,x in enumerate(q): p[x]=i   # igraph 1.0.0 returns old index at new position; tested on relabelled inputs
    return (f,v,tuple(sorted(tuple(sorted((p[x],p[y]))) for x,y in ed)))
def cn(V):
    V=np.array(V,float)
    if V.shape[1]==0: return ('pt',)
    return canon(slack(V)[1])
def prod(A,B): return np.array([list(a)+list(b) for a in A for b in B],float)
def join(A,B):
    p,q=A.shape[1],B.shape[1]
    return np.array([list(a)+[0]*q+[0] for a in A]+[[0]*p+list(b)+[1] for b in B],float)
def fsum(A,B):
    p,q=A.shape[1],B.shape[1]
    return np.array([list(a)+[0]*q for a in A]+[[0]*p+list(b) for b in B],float)
def classes(D):
    H={1:{}}; seg=np.array([[-1.],[1.]]); H[1][cn(seg)]=seg
    for d in range(2,D+1):
        H[d]={}
        for a in range(1,d//2+1):
            for X in H[a].values():
                for Y in H[d-a].values():
                    for Z in (prod(X,Y),fsum(X,Y)): H[d].setdefault(cn(Z),Z)
    C={0:{('pt',):np.zeros((1,0))}}
    for d in range(1,D+1):
        C[d]=dict(H[d])
        for a in range(1,d//2+1):
            for X in C[a].values():
                for Y in C[d-a].values(): Z=prod(X,Y); C[d].setdefault(cn(Z),Z)
        for a in range(0,d):
            b=d-1-a
            if b<a: break
            for X in C[a].values():
                for Y in C[b].values(): Z=join(X,Y); C[d].setdefault(cn(Z),Z)
    return H,C
def inDiff(B,z):
    n=len(B); m=B.shape[1]
    Aeq=np.vstack([np.hstack([B.T,-B.T]),np.r_[np.ones(n),np.zeros(n)],np.r_[np.zeros(n),np.ones(n)]])
    return linprog(np.zeros(2*n),A_eq=Aeq,b_eq=np.r_[z,1,1]).status==0
def flags(S):
    from functools import lru_cache
    @lru_cache(None)
    def F(face):
        if len(face)==1: return 1
        subs={frozenset(j for j in face if S[i,j]==0) for i in range(S.shape[0])}
        subs={s for s in subs if s and s!=face}
        mx=[s for s in subs if not any(s<t for t in subs)]
        return sum(F(s) for s in mx)
    return F(frozenset(range(S.shape[1])))
def ratio(V):
    V=np.array(V,float); d=V.shape[1]; S=slack(V)[1]
    if d==1: return 1.0
    diff=np.unique(np.round([a-b for a in V for b in V],9),axis=0)
    eq=ConvexHull(diff).equations; pol=eq[:,:-1]/(-eq[:,-1:])
    return ConvexHull(V).volume*ConvexHull(np.unique(np.round(pol,9),axis=0)).volume*math.factorial(d)**2/flags(S)
def maxcliques(ok,start,cand):
    out=[]
    def bk(R,P,X):
        if not P and not X: out.append(R); return
        p=max(P|X,key=lambda q:len(P&N[q]))
        for v in list(P-N[p]): bk(R|{v},P&N[v],X&N[v]); P=P-{v}; X=X|{v}
    N={i:{j for j in cand if j!=i and ok[i][j]} for i in cand}
    bk({start},{j for j in cand if j!=start and ok[start][j]},set()); return out
if __name__=='__main__':
    D=int(sys.argv[1]); H,C=classes(D)
    for d in range(1,D+1):
        r=[ratio(V) for V in C[d].values()]
        print('dim',d,'Hanner',len(H[d]),'Hanner faces',len(C[d]),'ratio range',min(r),max(r),flush=True)
    for d in range(2,D+1):
        t0=time.time(); found={}; bad={}; tested=0
        for B in C[d-1].values():
            B=np.array(B,float); m=d-1; A,S=slack(B); L=A[:,:-1]
            idx=[]
            for i in range(len(L)):
                if np.linalg.matrix_rank(L[idx+[i]])>len(idx): idx.append(i)
            inv=np.linalg.inv(L[idx]); Z=[]
            for s in itertools.product((-1,0,1),repeat=m):
                z=inv@np.array(s,float); w=L@z
                if np.abs(w-np.round(w)).max()<1e-7 and np.abs(w).max()<1.0001 and inDiff(B,z): Z.append(z)
            Z=np.array(Z); W=np.round(Z@L.T).astype(int); zero=[i for i in range(len(Z)) if not W[i].any()][0]
            key={tuple(w) for w in W}
            ok=[[tuple(W[i]-W[j]) in key for j in range(len(Z))] for i in range(len(Z))]
            seen=set()
            for Q in maxcliques(ok,zero,set(range(len(Z)))):
                rest=sorted(Q-{zero})
                for mask in range(1<<len(rest)):
                    T=frozenset([zero]+[rest[i] for i in range(len(rest)) if mask>>i&1])
                    if T in seen: continue
                    seen.add(T); tested+=1
                    V=np.vstack([np.c_[B,np.zeros(len(B))],np.c_[Z[sorted(T)],np.ones(len(T))]])
                    r=slack(V)
                    if r is None: continue
                    k=canon(r[1])
                    if k in found or k in bad: continue
                    if all(cn(reduce(V[row==0])) in C[d-1] for row in r[1]) and abs(ratio(V)-1)<1e-7: found[k]=V
                    else: bad[k]=ratio(V)
            print('  base with',len(B),'vertices: Z',len(Z),'tested',tested,round(time.time()-t0),'s',flush=True)
        print('DIM',d,'equality types',len(found),'class',len(C[d]),'equal sets:',set(found)==set(C[d]),
              '| other 2-level candidates',len(bad),'largest ratio',max(bad.values(),default=None),flush=True)
