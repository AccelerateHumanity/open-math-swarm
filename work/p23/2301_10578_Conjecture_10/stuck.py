import sys,random,warnings;warnings.filterwarnings('ignore')
from ears import *
rng=random.Random(5);D=cubic3(int(sys.argv[1]));R=int(sys.argv[2])
def rand3(n,p):
    while 1:
        G=nx.gnp_random_graph(n,p,seed=rng.randrange(10**9))
        if min(d for _,d in G.degree)>=3 and nx.node_connectivity(G)>=3: return G
D['K3N']=[nx.complete_bipartite_graph(3,k) for k in range(3,9)]+[nx.petersen_graph(),nx.dodecahedral_graph(),nx.cubical_graph()]
D['wheels']=[nx.wheel_graph(k) for k in range(5,12)]
D['rand']=[rand3(rng.choice([6,7,8,9,10]),rng.choice([.4,.5,.6])) for _ in range(60)]
for n,L in D.items():
    st=0;ex=None
    for G in L:
        for _ in range(R):
            c,m=attempt(G,rng)
            if c is None: st+=1; ex=ex or (m,list(G.edges))
    print(n,len(L),'attempts',len(L)*R,'stuck',st,ex,flush=True)
