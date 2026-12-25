"""Independent check of the two digraphs in solution.lean, arcs transcribed from adj9 and adj12."""
import networkx as nx
a9=lambda u,w: u!=w and ((u<=3 and w<=4) or (4<=u and 5<=w))
a12=lambda u,w: u!=w and ((u<=4 and w<=6) or (5<=u and 7<=w) or (u==7 and w==0))
for n,a in((9,a9),(12,a12)):
    G=nx.DiGraph([(u,w) for u in range(n) for w in range(n) if a(u,w)])
    print(n,"min semidegree",min(min(d for _,d in G.in_degree()),min(d for _,d in G.out_degree())),
          "sccs",[sorted(s) for s in nx.strongly_connected_components(G)],"loops",nx.number_of_selfloops(G))
    if n==9: print(" cycles through 4:",sum(4 in c for c in nx.simple_cycles(G)))
    else:
        H=G.copy(); H.remove_edge(7,0)
        print(" without arc (7,0), sccs:",[sorted(s) for s in nx.strongly_connected_components(H)])
        # a cycle through 5 and 6 would use (7,0) once, hence contain a path 0..7 through both
        P=G.copy(); P.remove_edge(7,0)
        print(" 5 to 6 or 6 to 5 path without (7,0):",nx.has_path(P,5,6),nx.has_path(P,6,5))
