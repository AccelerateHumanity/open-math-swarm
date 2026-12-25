# Nonzero spectrum of d^*d : C^k -> C^{k+1} for TU_n, sector with m letters X.
# basis: words of (length,label), label 1 -> 0, X -> 1, total length n+1, k = n+1-#letters
import numpy as np, sys
from collections import Counter
from functools import lru_cache
@lru_cache(None)
def words(N,L,m):
    if L==0: return [()] if N==0 and m==0 else []
    if m<0 or m>L or N<L: return []
    return [((c,a),)+w for c in range(1,N-L+2) for a in (0,1) for w in words(N-c,L-1,m-a)]
def dmat(n,m,k):
    L=n+1-k
    B=words(n+1,L,m); T={w:i for i,w in enumerate(words(n+1,L-1,m))}
    D=np.zeros((len(T),len(B)))
    for j,w in enumerate(B):
        pos=0
        for i in range(L-1):
            pos+=w[i][0]
            if w[i][1] and w[i+1][1]: continue
            # sign (-1)^{#edges of S before the new edge}
            v=w[:i]+((w[i][0]+w[i+1][0],w[i][1]|w[i+1][1]),)+w[i+2:]
            D[T[v],j]+=(-1)**(pos-(i+1))
    return D
def spec(n,m,k):
    D=dmat(n,m,k)
    if 0 in D.shape: return []
    G=D@D.T if D.shape[0]<D.shape[1] else D.T@D
    return [x for x in np.linalg.eigvalsh(G) if x>1e-8]
if __name__=="__main__":
    for n in range(1,int(sys.argv[1])+1):
        print("n",n,"target",2-2*np.cos(np.pi/(n+2)))
        for m in range(0,n+1):
            for k in range(0,n):
                s=spec(n,m,k)
                if s:
                    c=sorted(Counter(np.round(s,5)).items())
                    print(f"  m={m} r={n+1-m} k={k}:", " ".join(f"{a}"+(f"^{b}" if b>1 else "") for a,b in c[:int(sys.argv[2])]), f"[{len(s)}]")
