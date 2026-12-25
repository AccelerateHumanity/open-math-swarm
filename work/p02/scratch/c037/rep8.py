# Conj 4.3 (2610.12036), n=8: find all G with M_G(R_{2,8}) from Lemma 3.3 and look numerically for complex p in which all copies of G are dependent
import networkx as nx, itertools, numpy as np, sys
from scipy.optimize import least_squares
def tight(G):
    n=G.number_of_nodes()
    if G.number_of_edges()!=2*n-3: return False
    A=nx.to_numpy_array(G,nodelist=range(n)).astype(int)
    for k in range(4,n):
        for S in itertools.combinations(range(n),k):
            if A[np.ix_(S,S)].sum()//2>2*k-4: return False   # no tight proper subgraph >=4 vertices
    return True
# generate by 1-extensions from all Laman graphs (Henneberg)
def key(G): return nx.weisfeiler_lehman_graph_hash(G,iterations=4)
def add(D,G):
    k=key(G)
    for H in D.setdefault(k,[]):
        if nx.is_isomorphic(G,H): return
    D[k].append(G)
L=[nx.complete_graph(3)]
for n in range(3,8):
    D={}
    for G in L:
        for a,b in itertools.combinations(range(n),2):
            H=G.copy();H.add_edges_from([(n,a),(n,b)]);add(D,H)
        for a,b in list(G.edges):
            for c in range(n):
                if c not in(a,b):
                    H=G.copy();H.remove_edge(a,b);H.add_edges_from([(n,a),(n,b),(n,c)]);add(D,H)
    L=[g for v in D.values() for g in v]
    T=[g for g in L if tight(g)]
    acc=[]
    for G in T:
        ok=True;ne=list(nx.non_edges(G))
        for e in list(G.edges):
            for f in ne:
                H=G.copy();H.remove_edge(*e);H.add_edge(*f)
                if sorted(d for _,d in H.degree)==sorted(d for _,d in G.degree) and nx.is_isomorphic(G,H): ok=False
        if ok: acc.append(G)
    print(n+1,len(L),"Laman;",len(T),"without proper tight;",len(acc),"acceptable",[sorted(g.edges) for g in acc][:6],flush=True)
rng=np.random.default_rng(1)
def sol(G,n,tries=30):
    E=np.array(list(G.edges));perms=[rng.permutation(n) for _ in range(40)]
    Es=np.array([[ (q[a],q[b]) for a,b in E] for q in perms])
    fix=np.array([[0,0],[1,0],[0,1],[1,1]],complex)
    def dets(x,Es):
        P=np.vstack([fix,(x[:2*(n-4)]+1j*x[2*(n-4):]).reshape(n-4,2)])
        d=P[Es[...,0]]-P[Es[...,1]]; d/=np.sqrt((abs(d)**2).sum(-1,keepdims=True)+1e-12)
        R=np.zeros(Es.shape[:2]+(2*n,),complex);I,J=np.indices(Es.shape[:2])
        for k in(0,1): R[I,J,2*Es[...,0]+k]=d[...,k];R[I,J,2*Es[...,1]+k]=-d[...,k]
        # remove rigid motions: drop 3 columns (pin points 0 and x of 1)
        # points 0=(0,0), 1=(1,0): pin 0x,0y,1y
        return np.linalg.det(np.delete(R,[0,1,3],2)),P
    f=lambda x:(lambda d:np.concatenate([d.real,d.imag])*1e2)(dets(x,Es)[0])
    out=[]
    for _ in range(tries):
        r=least_squares(f,rng.normal(size=4*(n-4))*1.5,max_nfev=300)
        P=dets(r.x,Es)[1]
        tri=min(abs(np.linalg.det(np.c_[P[list(t)],[1,1,1]])) for t in itertools.combinations(range(n),3))
        out.append((r.cost,tri,abs(P).max()))
    out.sort();return [(f"{a:.1e}",f"{b:.1e}",f"{c:.1f}") for a,b,c in out[:12]]
K=nx.complete_bipartite_graph(3,3);print("K33 check (cost, min triangle, size)",sol(K,6,10))
print("prism",sol(nx.circular_ladder_graph(3),6,20))
for G in acc: print(sorted(G.edges),sol(G,8,20),flush=True)
