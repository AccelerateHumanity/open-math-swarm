"""Generate graphs: connected base graph (n<=7, or n=8 for single vertex) with pendant leaves attached."""
import sys, subprocess, networkx as nx, itertools
G6='/root/lab/tmp/nauty/pynauty-2.8.8.1/src/nauty2_8_8/geng'
out=sys.stdout
def emit(H):
    out.write(nx.to_graph6_bytes(H,header=False).decode())
for nb in range(2,9):
    for line in subprocess.run([G6,'-cq',str(nb)],capture_output=True,text=True).stdout.split():
        G=nx.from_graph6_bytes(line.encode())
        V=list(G)
        for v in V:
            for m in range(1,16-nb+1 if nb<=6 else 8-(nb-7)*2):
                if nb+m>15: break
                H=G.copy()
                for j in range(m): H.add_edge(v,('l',j))
                emit(nx.convert_node_labels_to_integers(H))
        if nb<=6:
            for v,w in itertools.combinations(V,2):
                for m1 in range(1,5):
                    for m2 in range(1,5):
                        if nb+m1+m2>13: continue
                        H=G.copy()
                        for j in range(m1): H.add_edge(v,('a',j))
                        for j in range(m2): H.add_edge(w,('b',j))
                        emit(nx.convert_node_labels_to_integers(H))
