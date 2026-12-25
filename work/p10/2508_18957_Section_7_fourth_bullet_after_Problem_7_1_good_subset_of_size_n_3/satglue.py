# SAT: n-vertex gadget, all good (K+1)-sets X must contain vertex 0 and be killed when 0 has one extra present red neighbour outside.
# (Two copies joined by the red edge 0-0' then have no good set of size 2K+2.)   usage n K
import sys, itertools as it, time
from pysat.solvers import Cadical153
from pysat.card import ITotalizer
n=int(sys.argv[1]); K=int(sys.argv[2])
s=Cadical153(); nv=0
def new():
    global nv; nv+=1; return nv
E={}
for u,v in it.combinations(range(n),2):
    a,b=new(),new(); s.add_clause([-a,-b])
    for c,x in ((0,a),(1,b)): E[u,v,c]=E[v,u,c]=x
G={}
for v in range(n):
    for c in (0,1):
        t=ITotalizer([E[u,v,c] for u in range(n) if u!=v],ubound=n-1,top_id=nv)
        nv=max(nv,t.top_id)
        for cl in t.cnf.clauses: s.add_clause(cl)
        G[v,c]=t.rhs
Y={}
def y(v,c,T):
    k=(v,c,T)
    if k not in Y:
        q=new(); Y[k]=q
        for u in T: s.add_clause([-q,E[u,v,c]])
        # present nbrs p=|T|(+1 if loaded), deg D=inner(+1): bad iff 2p>D
        m=2*len(T)-1 if (v,c)!=(0,0) else 2*(len(T)+1)-2   # inner degree must be <= m
        if m<0: s.add_clause([-q])
        elif m < len(G[v,c]): s.add_clause([-q,-G[v,c][m]])
    return Y[k]
for X in it.combinations(range(n),K+1):
    s.add_clause([y(v,c,T) for v in X for c in (0,1) for r in range(0 if (v,c)==(0,0) else 1,K+1) for T in it.combinations([u for u in X if u!=v],r)])
t0=time.time(); r=s.solve(); print(n,K,r,round(time.time()-t0,1))
if r:
    m=set(x for x in s.get_model() if x>0)
    print([(u,v,c) for (u,v,c),x in E.items() if u<v and x in m])
