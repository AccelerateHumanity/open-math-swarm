"""rank computations in S^{321} x S^{321} over F_p: W_3 full?  T_3 constituents and signs."""
import numpy as np, itertools
from chars import parts,chi,z
from math import factorial
p=32003
def polytab(cols): # cols: list of columns (top to bottom); returns dict rowtabloid->sign
    out={}
    def sgn(q): return (-1)**sum(q[i]>q[j] for i in range(len(q)) for j in range(i+1,len(q)))
    for hs in itertools.product(*[list(itertools.permutations(range(len(c)))) for c in cols]):
        rows=[set() for _ in range(3)]; s=1
        for c,h in zip(cols,hs):
            s*=sgn(h)
            for i,x in enumerate(h): rows[i].add(c[x])
        t=tuple(tuple(sorted(r)) for r in rows); out[t]=out.get(t,0)+s
    return out
tabs=[]
for a in itertools.combinations(range(6),3):
    r=[x for x in range(6) if x not in a]
    for b in itertools.combinations(r,2): tabs.append((a,b,tuple(x for x in r if x not in b)))
ix={t:i for i,t in enumerate(tabs)}
def vec(cols):
    v=np.zeros(60,dtype=np.int64)
    for t,s in polytab(cols).items(): v[ix[t]]+=s
    return v
def rref(M):
    M=M.copy()%p; r=0; piv=[]
    for c in range(M.shape[1]):
        nz=np.nonzero(M[r:,c])[0]
        if len(nz)==0: continue
        k=r+nz[0]; M[[r,k]]=M[[k,r]]; M[r]=M[r]*pow(int(M[r,c]),p-2,p)%p
        o=M[:,c].copy(); o[r]=0; w=np.nonzero(o)[0]; M[w]=(M[w]-np.outer(o[w],M[r]))%p
        piv.append(c); r+=1
        if r==M.shape[0]: break
    return M[:r],piv
G=list(itertools.permutations(range(6)))
allv=np.array([vec([[g[0],g[1],g[2]],[g[3],g[4]],[g[5]]]) for g in G])
Bs,piv=rref(allv); assert len(piv)==16
co=lambda v: v[piv]%p        # coordinates in the basis Bs (rref)
def act(g): # matrix on coords
    perm=[ix[tuple(tuple(sorted(g[x] for x in r)) for r in t)] for t in tabs]
    N=np.zeros_like(Bs); N[:,perm]=Bs; return N[:,piv]   # row i = g*b_i
A={g:act(g) for g in G}
def span(B,D):
    x,y=co(vec(B)),co(vec(D)); 
    return rref(np.array([np.outer(x@A[g]%p,y@A[g]%p).ravel()%p for g in G]))
def cyc(g):
    s=set();o=[]
    for i in range(6):
        if i not in s:
            c=0;j=i
            while j not in s: s.add(j); j=g[j]; c+=1
            o.append(c)
    return tuple(sorted(o,reverse=True))
rep={cyc(g):g for g in G}
def decomp(R,pv):
    M=R.reshape(-1,16,16); ch={}
    for c,g in rep.items():
        X=(A[g].T@M%p@A[g])%p; X=X.reshape(len(M),-1)[:,pv]; t=int(np.trace(X))%p; ch[c]=t if t<p//2 else t-p
    return {l:sum(ch[c]*chi(l,c)*(720//z(c)) for c in ch)//720 for l in parts(6)}
# canonical p3 rows bottom to top 1;2 3;4 5 6 (0-based) , q3 rows reversed
P=[[3,1,0],[4,2],[5]]; Q=[[5,2,0],[4,1],[3]]
R,pv=span(P,Q); print("dim W_3",len(pv),decomp(R,pv))
# no common transversal: B2 u B3 = D1, D2 u D3 = B1
B=[[0,1,2],[3,4],[5]]; D=[[3,4,5],[0,1],[2]]
R,pv=span(B,D); print("dim T_3",len(pv),{l:m for l,m in decomp(R,pv).items() if m})
