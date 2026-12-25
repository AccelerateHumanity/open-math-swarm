"""All irreps of S_n (Young orthogonal form); spectrum of sum of transpositions over edges of G."""
import numpy as np
def partitions(n,m=None):
    m=m or n
    if n==0: yield (); return
    for k in range(min(n,m),0,-1):
        for r in partitions(n-k,k): yield (k,)+r
def syt(lam):
    n=sum(lam); out=[]
    def go(sh,seq):  # seq: row of n, n-1, ...
        if not seq is None and len(seq)==n: out.append(tuple(reversed(seq))); return
        for r in range(len(sh)):
            if sh[r]>0 and (r==len(sh)-1 or sh[r]>sh[r+1]):
                s=list(sh); s[r]-=1; go(s,seq+[r])
    go(list(lam),[]); return out
def gens(lam):
    T=syt(lam); ix={t:i for i,t in enumerate(T)}; n=sum(lam); d=len(T)
    con=[]
    for t in T:
        c=[0]*len(lam); L=[]
        for r in t: L.append(c[r]-r); c[r]+=1
        con.append(L)
    S=[]
    for k in range(n-1):
        M=np.zeros((d,d))
        for i,t in enumerate(T):
            a=1/(con[i][k+1]-con[i][k]); M[i,i]=a
            u=list(t); u[k],u[k+1]=u[k+1],u[k]; j=ix.get(tuple(u))
            if j is not None and t[k]!=t[k+1]: M[i,j]=np.sqrt(1-a*a)
        S.append(M)
    return S
def spectrum(lam,edges,n):
    S=gens(lam); d=S[0].shape[0]; A=np.zeros((d,d))
    for i,j in edges:
        i,j=min(i,j),max(i,j)
        M=S[i]
        for k in range(i+1,j): M=S[k]@M@S[k]
        A+=M
    return np.linalg.eigvalsh(A)
def check(edges,n,verbose=True,stop=True):
    ok=True
    for lam in sorted(partitions(n),key=lambda l:-l[0]):
        if len(lam)>lam[0]: continue   # conjugate shape gives negated spectrum
        w=spectrum(lam,edges,n); e=np.abs(w-np.round(w)).max(); good=e<1e-7
        if verbose: print(lam,len(w),"INT" if good else "non-int",e, [round(x,4) for x in w if abs(x-round(x))>1e-7][:6],flush=True)
        ok&=good
        if stop and not ok: return False
    return ok
if __name__=="__main__":
    E=[(a,b) for a in range(9) for b in range(a+1,9) if (a//3==b//3) or (a%3==b%3)]
    print("K_{1,3}+iso test",check([(0,1),(0,2),(0,3)],6,False)); print("P4",check([(0,1),(1,2),(2,3)],4))
    print(len(E),check(E,9,True,False))
