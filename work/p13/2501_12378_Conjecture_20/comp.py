import numpy as np, sys
from spectra import *
def lap(n,m,k):
    N=len(words(n+1,n+1-k,m)); L=np.zeros((N,N))
    if k<n:
        D=dmat(n,m,k); L+=D.T@D
    if k>0:
        D=dmat(n,m,k-1); L+=D@D.T
    return L
if __name__=="__main__":
    for n in range(2,int(sys.argv[1])+1):
        lam=2-2*np.cos(np.pi/(n+2)); print("n",n,"lam",round(lam,5))
        for r in range(2,n+2):
            o=[]
            for k in range(0,n+1):
                if len(words(n+1,n+1-k,n+1-r))==0: continue
                L=lap(n,n+1-r,k); M=2*np.diag(np.diag(L))-abs(L)
                o.append((round(np.linalg.eigvalsh(L)[0],4),round(np.linalg.eigvalsh(M)[0],4)))
            print("  r",r,o)
    for n,m,k in [(3,2,1),(4,2,1),(4,2,2)]:
        L=lap(n,m,k)
        for i,w in enumerate(words(n+1,n+1-k,m)):
            f=lambda w:" ".join("1X"[a]+str(c) for c,a in w)
            print(n,m,k,f(w),"diag",L[i,i],{f(v):L[i,j] for j,v in enumerate(words(n+1,n+1-k,m)) if j!=i and abs(L[i,j])>1e-9})
