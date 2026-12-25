import re,networkx as nx
line=[l for l in open('run13.txt') if l.startswith('SOL')][0]
F=[list(map(int,x.split(','))) for x in re.findall(r'\[([\d,]+)\]',line)]
nxt={}
for f in F:
    for i in range(len(f)): nxt[(f[i],f[i-1])]=f[(i+1)%len(f)]
rot=[]
for v in range(48):
    s=x=min(a for (u,a) in nxt if u==v);l=[]
    while True:
        l.append(x);x=nxt[v,x]
        if x==s:break
    rot.append(l)
G=nx.Graph([(v,w) for v in range(48) for w in rot[v]])
def st(H,s,t):
    # brute st-numbering by ear insertion
    H=H.copy();assert H.has_edge(s,t)
    order=[s,t];
    while len(order)<H.number_of_nodes():
        inn=set(order);done=False
        for x in order:
            for y in H[x]:
                if y in inn: continue
                # path from y to some other in-vertex avoiding x
                K=H.subgraph([v for v in H if v not in inn])
                P=nx.single_source_shortest_path(K,y)
                for z,p in P.items():
                    for w in H[z]:
                        if w in inn and w!=x:
                            i,j=order.index(x),order.index(w)
                            if i<j: order[i+1:i+1]=p
                            else: order[j+1:j+1]=p[::-1]
                            done=True;break
                    if done:break
                if done:break
            if done:break
        assert done
    return order
orders=[]
for a in range(48):
    H=G.copy();H.remove_node(a);s,t=min(H.edges())
    o=st(H,s,t);pos={v:i for i,v in enumerate(o)}
    for v in H:
        if v!=s: assert any(pos[w]<pos[v] for w in H[v])
        if v!=t: assert any(pos[w]>pos[v] for w in H[v])
    orders.append((s,t,[pos.get(v,99) for v in range(48)]))
faceid={ (f[i],f[(i+1)%len(f)]):k for k,f in enumerate(F) for i in range(len(f))}
L=lambda x:'['+', '.join(map(str,x))+']'
print("def rotTable : List (List ℕ) :=\n  ["+",\n   ".join(L(r) for r in rot)+"]\n")
print("def faceTable : List (List ℕ) :=\n  ["+",\n   ".join(L([faceid[v,w] for w in rot[v]]) for v in range(48))+"]\n")
print("def stTable : List (ℕ × ℕ × List ℕ) :=\n  ["+",\n   ".join(f"({s}, {t}, {L(p)})" for s,t,p in orders)+"]\n")
