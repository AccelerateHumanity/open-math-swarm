import numpy as np, itertools, random, networkx as nx
P=2147483629
def rank(M):
    M=M.copy()%P; r=0; R,C=M.shape
    for c in range(C):
        nz=np.nonzero(M[r:,c])[0]
        if len(nz)==0: continue
        i=r+nz[0]
        if i!=r: M[[r,i]]=M[[i,r]]
        M[r]=M[r]*pow(int(M[r,c]),-1,P)%P
        rows=r+1+np.nonzero(M[r+1:,c])[0]
        if len(rows): M[rows]=(M[rows]-(M[rows,c][:,None]*M[r])%P)%P
        r+=1
        if r==R: break
    return r
def maxw(n,e): return max(d for d in range(n) if d*n-d*(d+1)//2<=e)
def rigid(G,d):
    n=G.number_of_nodes(); p=np.random.randint(0,P,(n,d),dtype=np.int64); E=list(G.edges()); M=np.zeros((len(E),n*d),dtype=np.int64)
    for k,(u,v) in enumerate(E): x=(p[u]-p[v])%P; M[k,u*d:u*d+d]=x; M[k,v*d:v*d+d]=(-x)%P
    return rank(M)==n*d-d*(d+1)//2, rank(M) , n*d-d*(d+1)//2
def klmd(n,delta): # largest d with bounds
    return max([d for d in range(1,n) if 2*delta>=n+d-2 and n*delta>=2*d*n-d*(d+1)],default=0)
def test(F,name):
    n=F.number_of_nodes(); G=nx.convert_node_labels_to_integers(nx.complement(F)); d=klmd(n,min(x for _,x in G.degree()))
    if d==0: return
    r=rigid(G,d)
    if not r[0] and not rigid(G,d)[0]: print("COUNTEREXAMPLE",name,n,d,r,flush=True)
if __name__=="__main__":
    for parts in [(2,)*m for m in range(2,9)]+[(3,)*m for m in range(3,7)]+[(4,)*m for m in range(3,6)]+[(5,)*3,(6,)*3,(5,)*4]:
        F=nx.disjoint_union_all([nx.complete_graph(s) for s in parts]); test(F,parts); print(parts,flush=True)
    from networkx.generators.atlas import graph_atlas_g
    comps=[g for g in graph_atlas_g() if g.number_of_nodes()>0 and nx.is_connected(g) and len(set(dict(g.degree()).values()))==1 and g.number_of_nodes()<=7]
    comps+= [nx.complete_bipartite_graph(4,4),nx.complete_bipartite_graph(5,5),nx.hypercube_graph(3),nx.petersen_graph()]
    from collections import defaultdict
    by=defaultdict(list)
    for g in comps: by[min(dict(g.degree()).values())].append(g)
    c=0
    for k in by:
        L=by[k]
        for m in range(1,6):
            for t in itertools.combinations_with_replacement(range(len(L)),m):
                if sum(L[i].number_of_nodes() for i in t)>16: continue
                test(nx.disjoint_union_all([L[i] for i in t]),(k,[L[i].number_of_nodes() for i in t])); c+=1
    print("regular unions",c,flush=True)
    random.seed(1)
    for it in range(4000):
        n=random.randint(5,14); k=random.randint(2,max(2,n//2)); 
        F=nx.empty_graph(n)
        pr=[(i,j) for i in range(n) for j in range(i)]; random.shuffle(pr)
        for i,j in pr:
            if F.degree(i)<k and F.degree(j)<k: F.add_edge(i,j)
        test(F,sorted(F.edges()))
    print("done")
