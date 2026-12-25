# G_0 = Petersen, G_{n+1} = three copies of G_n - e joined to two new vertices.
# Independent exact check: resistance and weak oddness by CP-SAT (no use of the recursion).
import networkx as nx, sys
from ortools.sat.python import cp_model
def resist(G):
    m=cp_model.CpModel(); x={}
    E=list(G.edges())
    for i,e in enumerate(E):
        for c in range(3): x[i,c]=m.NewBoolVar('')
        m.Add(sum(x[i,c] for c in range(3))<=1)
    for v in G:
        inc=[i for i,e in enumerate(E) if v in e]
        for c in range(3): m.Add(sum(x[i,c] for i in inc)<=1)
    m.Maximize(sum(x.values()))
    s=cp_model.CpSolver(); s.parameters.num_workers=2; s.parameters.max_time_in_seconds=600
    st=s.Solve(m); assert st==cp_model.OPTIMAL,(s.ObjectiveValue(),s.BestObjectiveBound())
    S=[e for i,e in enumerate(E) if not any(s.Value(x[i,c]) for c in range(3))]
    return len(S),S
def weak(G):
    # F even: degrees 0/2. Odd components are counted by marked vertices z: F-components are
    # 2-coloured by b (alternating along F) except at F-edges ending in a marked vertex,
    # i.e. deleting one vertex of each odd circuit leaves a bipartite graph; min #marks = #odd components.
    m=cp_model.CpModel(); E=list(G.edges())
    f=[m.NewBoolVar('') for _ in E]; b={v:m.NewBoolVar('') for v in G}; z={v:m.NewBoolVar('') for v in G}
    for v in G:
        inc=[f[i] for i,e in enumerate(E) if v in e]; t=m.NewBoolVar('')
        m.Add(sum(inc)==2*t); m.Add(z[v]>=1-t)
    for i,(u,v) in enumerate(E):
        m.AddBoolOr([f[i].Not(),z[u],z[v],b[u],b[v]]); m.AddBoolOr([f[i].Not(),z[u],z[v],b[u].Not(),b[v].Not()])
    m.Minimize(sum(z.values()))
    s=cp_model.CpSolver(); s.parameters.num_workers=2; s.parameters.max_time_in_seconds=600
    st=s.Solve(m); return s.StatusName(st),int(s.ObjectiveValue()),s.BestObjectiveBound()
def step(G,e):
    x,y=e; H=nx.Graph()
    for i in range(3):
        for a,b in G.edges():
            if {a,b}!={x,y}: H.add_edge((i,a),(i,b))
        H.add_edge((i,x),'u'); H.add_edge((i,y),'v')
    return nx.convert_node_labels_to_integers(H)
G=nx.petersen_graph()
for n in range(int(sys.argv[1])+1):
    assert all(d==3 for _,d in G.degree()) and nx.is_connected(G) and not nx.has_bridges(G)
    r,S=resist(G); print('n',n,'|V|',len(G),'r',r,"w'",weak(G),flush=True)
    G=step(G,S[0])
