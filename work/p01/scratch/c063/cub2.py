import sys,subprocess,networkx as nx,time
sys.argv=[sys.argv[0]]+sys.argv[1:]
D=sys.argv[1]
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
def run(gs):
    r=subprocess.run([D+'/zomb'],input='\n'.join(gs)+'\n',capture_output=True,text=True).stdout.split('\n')
    return [l.split(' ',2) for l in r if l]
g6=lambda G:nx.to_graph6_bytes(nx.convert_node_labels_to_integers(G),header=False).decode().strip()
t=time.time()
# n=16 special: rings of fragments G-e, and vertex substitution G-v into cubic graphs
Q=nx.hypercube_graph(3); Q=nx.convert_node_labels_to_integers(Q); K33=nx.complete_bipartite_graph(3,3); K4=nx.complete_graph(4); P=nx.circular_ladder_graph(3)
def ring(L):
    G=nx.Graph(); ends=[]
    for i,(H) in enumerate(L):
        e=next(iter(H.edges)); H=H.copy(); H.remove_edge(*e); G=nx.union(G,nx.relabel_nodes(H,{v:(i,v) for v in H})); ends.append(((i,e[0]),(i,e[1])))
    for i in range(len(L)): G.add_edge(ends[i][1],ends[(i+1)%len(L)][0])
    return G
def sub(G,v,H):
    H=nx.relabel_nodes(H,{x:('h',x) for x in H}); w=('h',0); a=list(H[w]); H.remove_node(w); b=list(G[v]); G=G.copy(); G.remove_node(v)
    U=nx.union(G,H)
    for x,y in zip(a,b): U.add_edge(x,y)
    return nx.convert_node_labels_to_integers(U)
S={'QQ':ring([Q,Q]),'QK4K4':ring([Q,K4,K4]),'K4^4':ring([K4]*4),'K33K33K4':ring([K33,K33,K4]),'K33K4K33?':ring([K33,K4,K33]),
'Q*Q':sub(Q,0,Q),'Q*K33':sub(K33,0,Q),'K33*K33':sub(K33,0,K33),'K33*K33*K33':sub(sub(K33,0,K33),6,K33),'mob16':nx.circulant_graph(16,[1,8]),'prism16':nx.circular_ladder_graph(8),'mob14':nx.circulant_graph(14,[1,7]),'prism14':nx.circular_ladder_graph(7),'Q*Q14b':sub(Q,1,Q)}
for k,G in S.items():
    assert all(d==3 for _,d in G.degree()) and nx.is_connected(G) and not nx.has_bridges(G)
    print(k,len(G),run([g6(G)])[0][1],round(time.time()-t,1),flush=True)
g=subprocess.run(['nauty-geng','-q','-c','-d3','-D3','14'],capture_output=True,text=True).stdout.split()
g=[x for x in g if not nx.has_bridges(nx.from_graph6_bytes(x.encode())) and nx.girth(nx.from_graph6_bytes(x.encode()))<5]
r=[]
with ThreadPoolExecutor(2) as ex:
    for q in ex.map(run,[g[i:i+10] for i in range(0,len(g),10)]):
        r+=q
        if time.time()-t>800: print('stop',len(r)); break
print('cubic14',len(g),len(r),Counter(x[1] for x in r),[x for x in r if int(x[1])<14][:8],flush=True)
