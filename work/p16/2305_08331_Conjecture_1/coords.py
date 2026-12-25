import networkx as nx, random
from verify import build
S='((((....)(((..).)(.(..)))(...))((..).)).)..'
T,G,l=build(S)
ok,emb=nx.check_planarity(G); pos0=nx.combinatorial_embedding_to_pos(emb,fully_triangulate=False)
def o(a,b,c): return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
E=[tuple(sorted(e)) for e in G.edges()]
def good(p):
    for u,v in E:
        if any(o(p[u],p[v],p[w])==0 for w in G if w not in(u,v)): return False
    for i,(a,b) in enumerate(E):
        for c,d in E[:i]:
            if {a,b}&{c,d}: continue
            if not(o(p[a],p[b],p[c])*o(p[a],p[b],p[d])>0 or o(p[c],p[d],p[a])*o(p[c],p[d],p[b])>0): return False
    return True
random.seed(1);k=20
while True:
    p={v:(k*x+random.randint(-k//3,k//3),k*y+random.randint(-k//3,k//3)) for v,(x,y) in pos0.items()}
    if good(p): break
    k+=1
par=[0]*32
for a,b in T.edges(): par[max(a,b)]=min(a,b)
print('E',sorted(E));print('par',par);print('leaves',l);print('X',[p[v][0] for v in range(32)]);print('Y',[p[v][1] for v in range(32)]);print([sorted(G[v]) for v in range(32)])
