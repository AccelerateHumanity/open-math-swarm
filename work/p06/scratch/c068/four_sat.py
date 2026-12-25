"""Random admissible graphs with small degrees: is Maj' <= 4? (SAT)"""
import sys, itertools, random, time, networkx as nx
sys.path.insert(0,'/home/user/open-math-swarm/work/p06/scratch/c068')
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType
def col(G,k):
    E=[tuple(sorted(e)) for e in G.edges()]; idx={e:i for i,e in enumerate(E)}
    v=lambda e,c: idx[e]*k+c+1
    top=len(E)*k; s=Cadical153()
    for e in E:
        s.add_clause([v(e,c) for c in range(k)])
    for (x,y) in E:
        N=[tuple(sorted((x,z))) for z in G[x] if z!=y]+[tuple(sorted((y,z))) for z in G[y] if z!=x]
        if not N: continue
        b=len(N)//2
        for c in range(k):
            cnf=CardEnc.atmost([v(f,c) for f in N],bound=b,top_id=top,encoding=EncType.seqcounter)
            top=max(top,cnf.nv)
            for cl in cnf.clauses: s.add_clause(cl)
    for e in E:
        for a,b in itertools.combinations(range(k),2): s.add_clause([-v(e,a),-v(e,b)])
    r=s.solve(); s.delete(); return r
rng=random.Random(5); T=time.time(); cnt=bad=need4=0
while time.time()-T<float(sys.argv[1]):
    n=rng.randint(4,14); w=[rng.random() for _ in range(5)]
    seq=rng.choices([1,2,3,4,5],w,k=n)
    if sum(seq)%2: seq[0]+=1
    G=nx.Graph(nx.configuration_model(seq,seed=rng.randrange(10**9))); G.remove_edges_from(list(nx.selfloop_edges(G)))
    ch=True
    while ch:
        ch=False
        for v in list(G):
            if G.degree(v)==2 and any(G.degree(u)==1 for u in G[v]): G.remove_node(v); ch=True
    if G.number_of_edges()<3: continue
    cnt+=1
    if not col(G,4): bad+=1; print("NOT 4",sorted(G.edges()),flush=True)
print(cnt,bad)
