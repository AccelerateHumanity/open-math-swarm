# search mutable lattices with irregular Hasse graph (Conj 5.10 of 2605.09601): enumerate small lattices by adding elements
from flips import *
import networkx as nx
# generate all lattices with n elements up to iso: meet-semilattice extension: add new minimal nonzero atoms below... use order-by-order
def lattices(maxn):
    # represent as strict upper order; build by adding coatom-like maximal elements to meet semilattices (with bottom 0)
    level=[[(1,)]] # downsets bitmasks incl. self
    cur={((1,)):1}
    for n in range(1,maxn):
        # cur: meet semilattices on n elements: tuple of downset masks
        for D in cur: yield D
        nxt={}
        seen={}
        for D in cur:
            full=(1<<n)-1
            # new maximal element with downset I: I an ideal containing 0, with I ∩ D[x] principal for all x
            P=set(D)
            for I in range(1,1<<n,2):
                if all((D[i]&I)==D[i] for i in range(n) if I>>i&1) and all((I&d) in P for d in D):
                    E=D+(I|1<<n,)
                    G=nx.DiGraph();G.add_nodes_from(range(n+1))
                    for i in range(n+1):
                        for j in range(n+1):
                            if i!=j and E[j]>>i&1: G.add_edge(i,j)
                    h=nx.weisfeiler_lehman_graph_hash(G,iterations=3)+str(sorted((G.in_degree(v),G.out_degree(v)) for v in G))
                    if any(nx.is_isomorphic(G,H) for H in seen.get(h,[])): continue
                    seen.setdefault(h,[]).append(G);nxt[E]=1
        cur=nxt
import time
t0=time.time()
cnt={}
def hc(D):
    n=len(D)
    return [(i,j) for j in range(n) for i in range(n) if i!=j and D[j]>>i&1 and not any(k!=i and k!=j and D[j]>>k&1 and D[k]>>i&1 for k in range(n))]
def mut(N,cov):
    R=allorders(N,cov)
    if len(R)!=N: return False
    for x in R:
        if not islattice(N,R[x]): return False
        ats=sum(a==x for a,b in R[x]); top=[z for z in range(N) if all(a!=z for a,b in R[x])][0]
        if ats!=sum(b==top for a,b in R[x]): return False
    return True
import sys
for D in lattices(int(sys.argv[1])):
    n=len(D);full=(1<<n)-1
    # add top -> lattice with n+1 elements (all lattices arise by removing top)
    E=D+((1<<(n+1))-1,)
    cov=hc(E);N=n+1
    deg=[0]*N
    for a,b in cov: deg[a]+=1;deg[b]+=1
    if deg[0]!=deg[N-1]: continue
    c=cnt.setdefault(N,[0,0,0]);c[0]+=1
    if mut(N,cov):
        c[1]+=1
        if len(set(deg))>1: c[2]+=1;print("COUNTEREXAMPLE",N,cov,flush=True)
print(cnt,time.time()-t0)
