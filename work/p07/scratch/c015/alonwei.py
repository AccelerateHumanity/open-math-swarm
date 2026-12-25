import networkx as nx, itertools, random
from ortools.sat.python import cp_model
def test(G,d,slack=2):
    n=G.number_of_nodes(); m=cp_model.CpModel()
    x={e:m.NewBoolVar('') for e in G.edges()}
    y={(v,k):m.NewBoolVar('') for v in G for k in range(d+1)}
    for v in G:
        m.AddExactlyOne([y[v,k] for k in range(d+1)])
        deg=sum(x[e] for e in G.edges(v) for e in [e if e in x else (e[1],e[0])])
        m.Add(deg==sum(k*y[v,k] for k in range(d+1)))
    for k in range(d+1):
        N=sum(y[v,k] for v in G)
        # |N - n/(d+1)|<=slack  ->  (d+1)N in [n-slack(d+1), n+slack(d+1)]
        m.Add((d+1)*N<=n+slack*(d+1)); m.Add((d+1)*N>=n-slack*(d+1))
    s=cp_model.CpSolver(); s.parameters.max_time_in_seconds=30; s.parameters.num_workers=1
    r=s.Solve(m); return s.StatusName(r)
fams=[]
for d in range(2,9):
    fams.append((f"K{d+1}",nx.complete_graph(d+1),d))
    fams.append((f"K{d},{d}",nx.complete_bipartite_graph(d,d),d))
for n in range(6,15,2): fams.append((f"Kn-PM{n}",nx.complement(nx.Graph([(2*i,2*i+1) for i in range(n//2)])),n-2))
for n in range(5,13): fams.append((f"Kn-Cn{n}",nx.complement(nx.cycle_graph(n)),n-3))
fams.append(("Petersen",nx.petersen_graph(),3))
random.seed(1)
for d in range(3,7):
  for n in range(d+2,22):
    if n*d%2: continue
    for t in range(5): fams.append((f"rr{d},{n}",nx.random_regular_graph(d,n,seed=random.randint(0,10**6)),d))
# slack 1 to see tightness
for name,G,d in fams:
    for sl in (2,1):
        st=test(G,d,sl)
        if st not in('OPTIMAL','FEASIBLE'): print(name,"slack",sl,st,flush=True)
print("done")
