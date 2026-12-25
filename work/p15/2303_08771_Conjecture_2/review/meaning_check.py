# Independent check, conventions as in arXiv:2303.08771: arb/zeta by brute force on small graphs
# (paper: zeta(K_n)=chi'(K_n), arb(K_n)=ceil(n/2)), and the forest property of the Lean colouring on H(3).
import networkx as nx, itertools as I
def cycles(G):
    return [[frozenset((c[i],c[(i+1)%len(c)])) for i in range(len(c))] for c in nx.simple_cycles(G)]
def least(G,broken):
    E=[frozenset(e) for e in G.edges()]; ix={e:i for i,e in enumerate(E)}
    S=set()
    for C in cycles(G):
        C=[ix[e] for e in C]
        S|= {frozenset(C)-{e} for e in C} if broken else {frozenset(C)}
    S=[s for s in S if not any(t<s for t in S)]
    by=[[s for s in S if max(s)==i] for i in range(len(E))]
    def go(k,i,c,used):
        if i==len(E): return True
        for a in range(min(k,used+1)):
            c.append(a)
            if not any(all(c[j]==a for j in s) for s in by[i]) and go(k,i+1,c,max(used,a+1)): return True
            c.pop()
        return False
    k=0
    while not go(k,0,[],0): k+=1
    return k
for n in range(1,7):
    print("K",n,"arb",least(nx.complete_graph(n),0),"zeta",least(nx.complete_graph(n),1))
print("forest P4",least(nx.path_graph(4),0),least(nx.path_graph(4),1),"C4",least(nx.cycle_graph(4),0),least(nx.cycle_graph(4),1))
tA=[0,0,2,3,3];tB=[2,2,1,1,2]
tT=[[0,1,3,2,0],[1,0,3,1,1],[3,3,0,0,3],[2,1,0,0,0],[0,1,3,0,0]]
for N in (2,3,6):
    F=[nx.Graph() for _ in range(4)]; seen=set()
    def add(x,y,c):
        assert frozenset((x,y)) not in seen; seen.add(frozenset((x,y))); F[c].add_edge(x,y)
    for s in range(4):
        for a in range(N): add(('s',s),('v',a),s)
    for a,b in I.product(range(N),repeat=2):
        for j in range(5):
            add(('v',a),(a,b,j),tA[j])
            if a!=b: add(('v',b),(a,b,j),tB[j])
            for l in range(j): 
                assert tT[j][l]==tT[l][j]; add((a,b,j),(a,b,l),tT[j][l])
    G=nx.Graph(); [G.add_edges_from(f.edges) for f in F]
    print("H",N,"n",len(G),"m",len(G.edges),"all classes forests:",all(nx.is_forest(f) for f in F))
N=4097
print("arb(H 4097)>=4: K_{4,N} edges",4*N,"> 3(n-1) =",3*(N+3))
