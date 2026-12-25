# SAT: is there a 2-edge-coloured graph on n vertices with NO good set of size K+1 (K=(n-1)//3)?
import sys, itertools as it, time
from pysat.solvers import Cadical153
from pysat.card import CardEnc, EncType, ITotalizer
n=int(sys.argv[1]); K=int(sys.argv[2]) if len(sys.argv)>2 else (n-1)//3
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
        G[v,c]=t.rhs   # rhs[k] true if deg>=k+1
Y={}
def y(v,c,T):
    k=(v,c,T)
    if k not in Y:
        q=new(); Y[k]=q
        for u in T: s.add_clause([-q,E[u,v,c]])
        if 2*len(T)-1 < len(G[v,c]): s.add_clause([-q,-G[v,c][2*len(T)-1]])
    return Y[k]
for X in it.combinations(range(n),K+1):
    s.add_clause([y(v,c,T) for v in X for c in (0,1) for r in range(1,K+1) for T in it.combinations([u for u in X if u!=v],r)])
t0=time.time(); r=s.solve(); print(n,K,r,round(time.time()-t0,1))
if r:
    m=set(x for x in s.get_model() if x>0)
    e=[(u,v,c) for (u,v,c),x in E.items() if u<v and x in m]; print(e)
