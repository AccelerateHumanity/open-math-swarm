import subprocess, networkx as nx, numpy as np, sys
def traces(A,K):
    M=np.eye(len(A),dtype=object); A=A.astype(object); out=[]
    for k in range(K): M=M.dot(A); out.append(int(np.trace(M)))
    return tuple(out)
for n,k in [(5,2),(5,3),(6,2),(6,3),(6,4),(7,3),(7,4),(7,5),(8,4),(8,5),(8,6),(7,2),(9,5),(9,6)]:
    N=2*n; r=n-k-1
    out=subprocess.run(['nauty-geng','-q',f'-d{r}',f'-D{r}',str(N)],capture_output=True,text=True).stdout.split()
    best=None;bestG=[]
    for g6 in out:
        H=nx.from_graph6_bytes(g6.encode()); A=1-np.eye(N,dtype=int)-nx.to_numpy_array(H,dtype=int)
        t=traces(A,N+1)
        if best is None or t<best: best=t;bestG=[H]
        elif t==best: bestG.append(H)
    desc=[sorted(len(c) for c in nx.connected_components(H)) for H in bestG]
    hasK=[any(len(c)==n-k and H.subgraph(c).number_of_edges()==(n-k)*(n-k-1)//2 for c in nx.connected_components(H)) for H in bestG]
    print(n,k,'#graphs',len(out),'#minimizers',len(bestG),'complement comps',desc,'has K_{n-k} comp',hasK,flush=True)
