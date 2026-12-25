# is there always a colouring with x_i(v)<=0 at every vertex of degree>=4 ?
import networkx as nx, random, sys
from pysat.solvers import Cadical153
from pysat.card import CardEnc
def solve(G,strict):
    E=[tuple(sorted(e)) for e in G.edges()]; id={e:i for i,e in enumerate(E)}; top=[3*len(E)]
    V=lambda e,c:3*id[tuple(sorted(e))]+c+1; cl=[]
    def atmost(l,b,cond=None):
        if b>=len(l): return
        if b<0: cl.append([cond] if cond else []); return
        r=CardEnc.atmost(l,b,top_id=top[0],encoding=1); top[0]=max(top[0],r.nv)
        cl.extend([c+([cond] if cond else []) for c in r.clauses])
    for e in E:
        cl.append([V(e,c) for c in range(3)]); cl+= [[-V(e,a),-V(e,b)] for a in range(3) for b in range(a)]
        u,v=e; adj=[f for f in list(G.edges(u))+list(G.edges(v)) if tuple(sorted(f))!=e]
        for c in range(3): atmost([V(f,c) for f in adj],(G.degree(u)+G.degree(v))//2-1)
    if strict:
        for v in G:
            if G.degree(v)>=4:
                for c in range(3): atmost([V(f,c) for f in G.edges(v)],G.degree(v)//2)
    with Cadical153(bootstrap_with=cl) as s: return s.solve()
if __name__=='__main__':
    for G in nx.graph_atlas_g():
        if G.number_of_edges() and nx.is_connected(G) and all(d%2==0 for _,d in G.degree()):
            a,b=solve(G,0),solve(G,1)
            if not(a and b): print(a,b,G.edges())
    bad=0
    for it in range(int(sys.argv[1])):
        G=nx.random_regular_graph(4,random.randint(5,14),seed=it)
        if it%3:
            for e in random.sample(list(G.edges()),random.randint(0,G.number_of_edges()//it%3+3)):
                G.remove_edge(*e); x=G.number_of_nodes(); G.add_edges_from([(e[0],x),(x,e[1])])
        if nx.is_connected(G):
            a,b=solve(G,0),solve(G,1)
            if not(a and b): print(a,b,sorted(G.edges())); bad+=1
    print('done',bad)
