"""List (K, attachment set) for which some labelling is stuck. Classes = distinct H-neighbours a_1<...<a_m, each with (p,q)."""
import networkx as nx, itertools, sys
from networkx.generators.atlas import graph_atlas_g
def res(K):
    R={}
    for x in K:
        st=[(x,)]
        while st:
            P=st.pop()
            if len(P)>1: R.setdefault((x,P[-1]),set()).add(len(P)%3)
            for y in K[P[-1]]:
                if y not in P: st.append(P+(y,))
    return R
def stuck(K,A,R,mincl):
    """build classes from lowest to highest; each class = set of attached vertices with label (p,q)"""
    A=sorted(A); sols=[]
    def rec(rem,cl,qallow):
        # qallow[x] = set of q values still possible for x
        if not rem:
            if len(cl)>=mincl: return list(cl)
            return None
        if len(rem)+len(cl)<mincl: return None
        for r in range(1,len(rem)+1):
            for C in itertools.combinations(rem,r):
                Q=set.intersection(*(qallow[x] for x in C))
                if not Q: continue
                rest=[x for x in rem if x not in C]
                for p in range(3):
                    nq={y:{q for q in qallow[y] if all((1-p-q)%3 not in R[x,y] for x in C)} for y in rest}
                    if all(nq.values()):
                        z=rec(rest,cl+[(C,p,min(Q))],nq)
                        if z: return z
        return None
    return rec(A,[],{x:{0,1,2} for x in A})
if __name__=='__main__':
    N=int(sys.argv[1]); mincl=int(sys.argv[2])
    for K in graph_atlas_g():
        n=len(K)
        if n<2 or n>N or not nx.is_connected(K) or min(d for _,d in K.degree)<2: continue
        R=res(K); must={v for v in K if K.degree(v)==2}
        free=[v for v in K if v not in must]; seen=[]
        for r in range(len(free)+1):
            for B in itertools.combinations(free,r):
                A=must|set(B)
                if len(A)<mincl: continue
                # 3-connectivity of G with H contracted to a big clique on the classes (necessary: K+hub is 2-connected etc.)
                J=nx.Graph(K); J.add_edges_from((x,'h') for x in A)
                if nx.node_connectivity(J)<2: continue
                if any(len([1 for c in nx.connected_components(nx.subgraph(K,set(K)-{v})) if len(c&A)==0]) for v in K): continue
                L=nx.Graph(K); nx.set_node_attributes(L,{v:int(v in A) for v in K},'a')
                if any(nx.is_isomorphic(L,M,node_match=lambda a,b:a==b) for M in seen): continue
                seen.append(L)
                z=stuck(K,A,R,mincl)
                if z: print(n,list(K.edges),'A',sorted(A),'classes(C,p,q):',z,flush=True)
