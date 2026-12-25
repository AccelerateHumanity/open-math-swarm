"""Transcribe the Lean definitions (sInf over k>=0 of colourings into Fin k) and test small/degenerate graphs,
known values from the paper (zeta(K_n)=chi'(K_n), arb(K_n)=ceil(n/2)), and C_n."""
import itertools, networkx as nx
def data(G):
    E=[frozenset(e) for e in G.edges()]; ix={e:i for i,e in enumerate(E)}
    return len(E),[[ix[frozenset((c[i],c[(i+1)%len(c)]))] for i in range(len(c))] for c in nx.simple_cycles(G)]
def least(m,sets):
    k=0
    while True:
        col=[None]*m
        by=[[] for _ in range(m)]
        for s in sets: by[max(s)].append(s)
        def rec(i):
            if i==m: return True
            for a in range(min(k,1+max([c for c in col[:i]],default=-1)+1)):
                col[i]=a
                if all(len({col[j] for j in s})>1 for s in by[i]) and rec(i+1): return True
            col[i]=None; return False
        if rec(0): return k
        k+=1
def inv(G):
    m,C=data(G)
    return least(m,C), least(m,[[f for f in c if f!=e] for c in C for e in c])
for name,G in [("empty0",nx.empty_graph(0)),("empty3",nx.empty_graph(3)),("K2",nx.path_graph(2)),("P5",nx.path_graph(5)),
  ("C3",nx.cycle_graph(3)),("C4",nx.cycle_graph(4)),("C7",nx.cycle_graph(7)),("K4",nx.complete_graph(4)),("K5",nx.complete_graph(5)),
  ("K_{3,3}",nx.complete_bipartite_graph(3,3)),("Petersen",nx.petersen_graph())]:
    print(name,"(arb,zeta)=",inv(G))
