"""Second route to strictness: spectral radii of the depth transfer matrix T_m, its two cyclic
components U (append possible) and V (q>=m, blocks only), and the hybrid (append iff q<m, block iff i+p<m+1)."""
import numpy as np, networkx as nx
from math import comb
c=lambda i,d: int(d==0) if i==0 else (d*comb(2*i-d,i)//(2*i-d) if 1<=d<=i else 0)
def edges(m,r):   # append iff q<m, block iff i+p<r; q capped at m, p capped at r
    for p in range(r+1):
        for q in range(m+1):
            if q<m: yield (p,q),(min(p+1,r),0),1,1
            for i in range(r-p):
                for d in range(i+1):
                    if c(i,d): yield (p,q),(d,min(q+i+1,m)),i+1,c(i,d)
def comps(m,r):
    es=list(edges(m,r));G=nx.DiGraph((a,b) for a,b,_,_ in es)
    out=[]
    for S in nx.strongly_connected_components(G):
        E=[e for e in es if e[0] in S and e[1] in S]
        if not E: continue
        ix={s:j for j,s in enumerate(sorted(S))}
        lo,hi=0.2,1.0
        for _ in range(45):
            x=(lo+hi)/2;A=np.zeros((len(S),)*2)
            for a,b,e,w in E:A[ix[a],ix[b]]+=w*x**e
            if max(abs(np.linalg.eigvals(A)))<1:lo=x
            else:hi=x
        out.append((1/lo,S))
    return out
for m in range(2,9):
    C=comps(m,m);Hy=comps(m,m+1)
    U=next(z for z in C if (1,0) in z[1] and (0,1) in z[1]);V=next(z for z in C if (0,m) in z[1])
    U2=next(z for z in Hy if (1,0) in z[1]);V2=next(z for z in Hy if (0,m) in z[1])
    assert all(len(S)==1 and abs(a-1)<1e-6 for a,S in C if S not in (U[1],V[1]))
    assert (m,0) in U2[1] and (m,0) not in U[1] and U[1]<U2[1] and V[1]<=V2[1]
    a=max(U[0],V[0]);h=max(U2[0],V2[0]);M=max(z[0] for z in comps(m+1,m+1))
    print(m,"U %.6f V %.6f alpha %.6f hybrid U %.6f V %.6f next alpha %.6f"%(U[0],V[0],a,U2[0],V2[0],M),flush=True)
    assert U[0]<U2[0]-1e-4 and V[0]<V2[0]-1e-4 and h<=M+1e-9
print("ok")
