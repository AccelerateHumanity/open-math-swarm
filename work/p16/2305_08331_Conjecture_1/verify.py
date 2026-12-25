# Independent check (no DP): build graph from bracket string, enumerate all 6-cycles by brute-force DFS, check planarity.
import sys, networkx as nx
def build(s):
    G=nx.Graph(); st=[];leaves=[];c=0
    for ch in '('+s+')':
        if ch==')': st.pop(); continue
        v=c;c+=1
        G.add_node(v)
        if st: G.add_edge(st[-1],v)
        if ch=='(': st.append(v)
        else: leaves.append(v)
    T=G.copy()
    for a,b in zip(leaves,leaves[1:]+leaves[:1]): G.add_edge(a,b)
    return T,G,leaves
def cyc(G,k):
    out=0
    def go(p):
        nonlocal out
        if len(p)==k:
            out+= p[0] in G[p[-1]]; return
        for w in G[p[-1]]:
            if w>p[0] and w not in p: go(p+[w])
    for v in G: go([v])
    return out//2
if __name__=='__main__':
    for s in sys.argv[1:]:
        T,G,l=build(s); n=len(G)
        assert nx.is_tree(T) and all((T.degree(v)==1)==(v in l) and T.degree(v)!=2 for v in T) and nx.check_planarity(G)[0]
        print(s,'n',n,'e',G.number_of_edges(),'8(n-1)/5',8*(n-1)/5,'cycles by length',{k:cyc(G,k) for k in range(3,9)})
