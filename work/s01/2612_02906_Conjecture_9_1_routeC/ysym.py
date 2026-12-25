"""rank of span{e_C (x) a_R : (C,R) columns/rows of a tableau of shape mu} inside S^mu (x) S^mu, vs (f^mu)^2.
Uses |a_R> ~ projection of tabloid R to S^mu; <e_C,.> ; matrix units |a_R><e_C| recorded by pairing with e_C', a_R'."""
import itertools,random,sys
import numpy as np
P=32749
def parts(n,mx):
    if n==0: yield (); return
    for k in range(min(n,mx),0,-1):
        for r in parts(n-k,k): yield (k,)+r
def rank(M):
    M=M%P;r=0
    for c in range(M.shape[1]):
        nz=np.nonzero(M[r:,c])[0]
        if len(nz)==0: continue
        i=r+nz[0]; M[[r,i]]=M[[i,r]]; M[r]=M[r]*pow(int(M[r,c]),P-2,P)%P
        o=np.nonzero(M[r+1:,c])[0]+r+1
        M[o]=(M[o]-np.outer(M[o,c],M[r]))%P; r+=1
        if r==M.shape[0]: break
    return r
def coef(T,rows):  # coefficient of tabloid 'rows' (row of each entry) in e_T ; T list of columns top->bottom
    s=1
    for c in T:
        v=[rows[x] for x in c]
        if sorted(v)!=list(range(len(c))): return 0
        for i in range(len(v)):
            for j in range(i): s*=1 if v[j]<v[i] else -1
    return s
def test(mu):
    n=sum(mu); mc=[sum(1 for x in mu if x>j) for j in range(mu[0])]
    base=[]; k=0
    lab={}
    for j,l in enumerate(mc):
        for i in range(l): lab[(i,j)]=k;k+=1
    def cols(g): return [[g[lab[(i,j)]] for i in range(l)] for j,l in enumerate(mc)]
    def rows(g):
        r=[0]*n
        for (i,j),k in lab.items(): r[g[k]]=i
        return tuple(r)
    # standard polytabloids basis & tabloids dual
    perms=list(itertools.permutations(range(n)))
    tabl=sorted(set(rows(g) for g in perms))
    # choose f columns: random tests
    f=None
    E=[];seen=set()
    A={}
    allE={}
    for g in perms:
        key=tuple(tuple(sorted(c)) for c in cols(g)); allE.setdefault(key,cols(g))
    Ek=list(allE); Emat=np.array([[coef(allE[k],t) for t in tabl] for k in Ek],dtype=np.int64)
    # Gram-type matrix G[C][R]=<e_C,{R}>; row space of dimension f. choose f independent rows C* and columns R*
    f=rank(Emat.copy())
    # e_C coords in terms of functionals {R*}: Emat[C,R*]; a_R coords in terms of functionals e_C*: Emat[C*,R]
    def indep(M):
        idx=[];B=np.zeros((0,M.shape[1]),dtype=np.int64);piv=[]
        for i in range(M.shape[0]):
            v=M[i]%P
            for b,p in zip(B,piv): v=(v-v[p]*b)%P
            nz=np.nonzero(v)[0]
            if len(nz): v=v*pow(int(v[nz[0]]),P-2,P)%P; B=np.vstack([B,v]);piv.append(nz[0]);idx.append(i)
            if len(idx)==f: break
        return idx
    Cs=indep(Emat);Rs=indep(Emat.T)
    ec=Emat[:,Rs]%P; ar=Emat[Cs,:].T%P
    I,J=np.nonzero(Emat)
    sel=np.random.permutation(len(I))[:max(4*f*f+50,200)]
    if len(I)<=6*f*f+300: sel=np.arange(len(I))
    M=np.einsum('ka,kb->kab',ec[I[sel]],ar[J[sel]]).reshape(len(sel),f*f)%P
    return f,rank(M),len(I)
for n in range(2,int(sys.argv[1])+1):
    for mu in parts(n,n):
        f,r,c=test(mu)
        print(mu,"f^2=",f*f,"rank",r,"" if r==f*f else "<<<<< deficient  pairs=%d"%c,flush=True)
