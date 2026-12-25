"""Exact witnesses. On k-subsets L is an integer symmetric matrix with spectrum in [0,2m]. If all eigenvalues
were integers, prod_{t=0}^{2m}(L-t) would be the zero matrix. We exhibit an integer vector on which the product is
nonzero modulo the prime p=2^31-1: a rigorous proof of non-integrality (zero result: inconclusive)."""
import numpy as np, networkx as nx, itertools as it, sys
p=2**31-1; rng=np.random.default_rng(1)
def Lk(G,k):
    V=sorted(G); ix={v:i for i,v in enumerate(V)}; E=[(ix[a],ix[b]) for a,b in G.edges]
    S=list(it.combinations(range(len(V)),k)); P={s:i for i,s in enumerate(S)}
    M=np.zeros((len(S),)*2,dtype=np.int64)
    for s,i in P.items():
        q=set(s)
        for a,b in E:
            if (a in q)!=(b in q): M[i,i]+=1; M[i,P[tuple(sorted(q^{a,b}))]]-=1
    return M
def nonint(G,k):
    M=Lk(G,k); x=rng.integers(0,p,len(M))
    assert (M==M.T).all() and int(np.abs(M).sum(1).max())*p<2**62
    for t in range(2*G.number_of_edges()+1): x=(M@x-t*x)%p
    return bool(x.any())
if __name__=="__main__":
    # sanity: integral cases must return False
    assert not nonint(nx.complete_multipartite_graph(2,2,3),2) and not nonint(nx.star_graph(5),3)
    if sys.argv[1]=="T9":
        print("T9 non-integral on pairs:",nonint(nx.convert_node_labels_to_integers(nx.line_graph(nx.complete_graph(9))),2)); sys.exit()
    for fn in sys.argv[1:]:
        c={2:0,3:0,"none":0}
        for l in open(fn):
            if l[0]=='#': continue
            G=nx.from_graph6_bytes(l.strip().encode())
            for k in (2,3):
                if nonint(G,k): c[k]+=1; break
            else: c["none"]+=1; print("UNRESOLVED",l.strip())
            if k==3: print("pair test passes:",l.strip(),"regular" if nx.is_regular(G) else "")
        print(fn,"settled on pairs/triples/unresolved:",c,flush=True)
