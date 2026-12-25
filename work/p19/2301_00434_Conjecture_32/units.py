"""Small random base graphs with a gadget (C5, C4, P5, C8, C5 by an edge, subdivided K4, ...) at every base vertex, plus a few random edges.
usage: units.py seed count n1,n2,..."""
import random,sys,networkx as nx
R=random.Random(int(sys.argv[1]));cnt=int(sys.argv[2]);N=[int(x) for x in sys.argv[3].split(',')];seen=set()
c=nx.cycle_graph
G5e=nx.Graph([(0,1),(1,2),(2,3),(3,4),(4,5),(5,1)])
G5l=nx.Graph([(0,1),(0,2),(2,3),(3,4),(4,5),(5,6),(6,2)])
two=nx.Graph([(0,1),(1,2),(2,3),(3,4),(4,0),(0,5),(5,6),(6,7),(7,8),(8,0)])
P5=nx.Graph([(0,1),(1,2),(0,3),(3,4)])
sk4=nx.Graph();k=4
for x in range(4):
    for y in range(x):sk4.add_edge(x,k);sk4.add_edge(y,k);k+=1
th=nx.Graph([(0,1),(1,2),(2,3),(3,4),(4,0),(2,5),(5,6),(6,0)])
U=[(c(5),6),(P5,3),(c(8),2),(G5e,2),(G5l,2),(two,1),(sk4,2),(th,1),(nx.path_graph(2),4),(nx.path_graph(1),2),(nx.path_graph(3),1),(c(4),1),(c(7),1)]
pool=[g for g,w in U for _ in range(w)]
fails=0
while len(seen)<cnt:
    n=R.choice(N);b=R.randint(2,6);B=nx.Graph();B.add_nodes_from(range(b))
    for i in range(1,b):B.add_edge(i,R.randrange(i))
    for _ in range(R.randint(0,3)):
        x,y=R.sample(range(b),2);B.add_edge(x,y)
    G=B.copy();m=b
    for i in range(b):
        H=R.choice(pool);r=R.randrange(len(H)) if R.random()<.4 else 0
        f={r:i}
        for x in H:
            if x!=r:f[x]=m;m+=1
        G.add_edges_from((f[x],f[y]) for x,y in H.edges())
    if m>n or m<n-1:continue
    if m==n-1:G.add_edge(m,R.randrange(m));m+=1
    for _ in range(R.choice([0,0,0,1,1,2])):
        x,y=R.sample(range(m),2);G.add_edge(x,y)
    h=(m,nx.weisfeiler_lehman_graph_hash(G,iterations=4))
    if h in seen:
        fails+=1
        if fails>50*cnt:break
        continue
    seen.add(h);p=list(range(m));Q=nx.Graph();Q.add_nodes_from(p);Q.add_edges_from(G.edges());print(nx.to_graph6_bytes(Q,header=False).decode().strip())
