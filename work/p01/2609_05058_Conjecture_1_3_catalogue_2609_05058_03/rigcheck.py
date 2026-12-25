# Certify Maxwell-sharpness of complements G of graphs F read as graph6 from stdin.
# d = M(G) = n-1-r0, r0 = min r with r(r+1)/2 >= |E(F)|.  We pick random integer points p,
# compute rank of the rigidity matrix R(G,p) mod the prime Q.  rank = dn - C(d+1,2) mod Q
# implies the same rank over Q at that integer point, hence G is generically d-rigid (n>=d+1).
import sys, numpy as np, networkx as nx, random
Q=2147483629  # prime < 2^31
def rank_mod(M):
    M=M%Q; rows,cols=M.shape; rk=0
    for c in range(cols):
        nz=np.nonzero(M[rk:,c])[0]
        if len(nz)==0: continue
        piv=rk+nz[0]
        if piv!=rk: M[[rk,piv]]=M[[piv,rk]]
        inv=pow(int(M[rk,c]),Q-2,Q)
        M[rk]=(M[rk]*inv)%Q
        col=M[:,c].copy(); col[rk]=0
        idx=np.nonzero(col)[0]
        if len(idx):
            M[idx]=(M[idx]-(col[idx,None]*M[rk][None,:])%Q)%Q
        rk+=1
        if rk==rows: break
    return rk
def r0(E):
    r=0
    while r*(r+1)//2<E: r+=1
    return r
def sharp(F,tries=3):
    n=F.number_of_nodes(); E=F.number_of_edges(); d=n-1-r0(E)
    if d<=0: return True,d
    G=nx.complement(F); edges=list(G.edges())
    target=d*n-d*(d+1)//2
    if len(edges)<target: return False,d
    for t in range(tries):
        P=np.array([[random.randrange(Q) for _ in range(d)] for _ in range(n)],dtype=np.int64)
        R=np.zeros((len(edges),d*n),dtype=np.int64)
        for i,(u,v) in enumerate(edges):
            diff=(P[u]-P[v])%Q
            R[i,u*d:(u+1)*d]=diff; R[i,v*d:(v+1)*d]=(-diff)%Q
        if rank_mod(R)==target: return True,d
    return False,d
if __name__=="__main__":
    tot=0;bad=0
    for line in sys.stdin:
        line=line.strip()
        if not line or line.startswith('>'): continue
        F=nx.from_graph6_bytes(line.encode()); tot+=1
        ok,d=sharp(F)
        if not ok: bad+=1; print("NOT CERTIFIED",line,"d=",d,flush=True)
    print("graphs",tot,"not certified",bad)
