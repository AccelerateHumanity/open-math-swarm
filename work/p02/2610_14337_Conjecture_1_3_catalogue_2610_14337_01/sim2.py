# Var(H_n)/n^{1-2/d} at sizes outside the trivial regime n <= pi^d, plus the pair-insertion increment
# F = H(Y+{x,x'}) - H(Y), x,x' independent uniform. Matching: blossom (pymatching) on the k-nearest-neighbour graph.
import numpy as np, pymatching, sys, time
from scipy.spatial import cKDTree
def H(P,k):
    n=len(P); k=min(k,n-1)
    D,I=cKDTree(P).query(P,k=k+1)
    i=np.repeat(np.arange(n),k); j=I[:,1:].ravel(); w=D[:,1:].ravel()
    a=np.minimum(i,j); b=np.maximum(i,j)
    _,u=np.unique(a*n+b,return_index=True); a,b,w=a[u],b[u],w[u]
    m=pymatching.Matching()
    for x,y,z in zip(a.tolist(),b.tolist(),w.tolist()): m.add_edge(x,y,weight=z)
    e=m.decode_to_matched_dets_array(np.ones(n,dtype=np.uint8))
    assert len(e)==n//2 and len(set(e.ravel().tolist()))==n
    # pymatching may join two points through a path; the direct edge is never longer
    return np.sqrt(((P[e[:,0]]-P[e[:,1]])**2).sum(1)).sum()
if __name__=="__main__":
    if sys.argv[1]=="check":
        import networkx as nx
        rng=np.random.default_rng(5)
        for d in (2,4,8):
            errs=[]
            for _ in range(8):
                P=rng.random((100,d)); G=nx.Graph(); Q=np.sqrt(((P[:,None]-P[None])**2).sum(-1))
                for i in range(100):
                    for j in range(i): G.add_edge(i,j,weight=Q.max()+1-Q[i,j])
                ex=sum(Q[i,j] for i,j in nx.max_weight_matching(G,True)); errs.append(H(P,20)-ex)
            print("check d",d,"max excess over exact",max(errs),"min",min(errs),flush=True)
        for d in (4,10):
            P=rng.random((1000,d)); print("k test d",d,[round(H(P,k),5) for k in (10,20,40)],flush=True)
    else:
        n=int(sys.argv[2]); N=int(sys.argv[3]); rng=np.random.default_rng(n)
        for d in map(int,sys.argv[4:]):
            t=time.time(); h=[];f=[]
            for _ in range(N):
                P=rng.random((n+2,d)); a=H(P[:n],15); h.append(a); f.append(H(P,15)-a)
            s=n**(-1/d); v=np.var(h,ddof=1)
            print(f"n={n} d={d} N={N} n/pi^d={n/np.pi**d:.2g} Var/n^(1-2/d)={v/(n*s*s):.4f} (+-{np.sqrt(2/N)*100:.0f}%) F: mean/(2EH/n)={np.mean(f)/(2*np.mean(h)/n):.3f} VarF/s^2={np.var(f)/s**2:.4f} t={time.time()-t:.0f}",flush=True)
