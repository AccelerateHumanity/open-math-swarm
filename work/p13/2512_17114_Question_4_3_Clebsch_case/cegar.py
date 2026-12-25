# CEGAR: does every ordering of the 16 weights admit an order-only certificate?
import itertools, time
from pysat.solvers import Cadical153, Glucose4
from pysat.card import CardEnc
E=[1,2,4,8,15]
adj=lambda x,y:(x^y) in E
V=range(16)
P=[(x,y) for x in V for y in V if x<y and not adj(x,y)]
dual={p:tuple(z for z in V if adj(z,p[0]) and adj(z,p[1])) for p in P}
assert all(len(d)==2 and dual[d]==p for p,d in dual.items())
# automorphisms: translations x permutations of the five generators
auts=[]
for pi in itertools.permutations(E):
    lin=[0]*16
    for x in V:
        for i in range(4):
            if x>>i&1: lin[x]^=pi[i]
    for t in V: auts.append([v^t for v in lin])
assert len(auts)==1920 and all(adj(a[x],a[y])==adj(x,y) for a in auts[::97] for x in V for y in V)
# vars: L(x,y), x<y : true iff x before y ; Z x
n=0;O={}
for x in V:
    for y in V:
        if x<y: n+=1;O[x,y]=n;O[y,x]=-n
Zv={}
for x in V: n+=1;Zv[x]=n
M=Cadical153()
for x,y,z in itertools.permutations(V,3): M.add_clause([-O[x,y],-O[y,z],O[x,z]])
for x,y in itertools.permutations(V,2): M.add_clause([-Zv[y],-O[x,y],Zv[x]])
M.add_clause([-Zv[x] for x in V])
pn={}
c=0
for p in P:
    c+=1;pn[p]=c
def find(rank,zero):
    # disjoint pairs {s<t}, s positive; duals saturated or zero
    base=[]
    av=[p for p in P if p[0] not in zero and p[1] not in zero]
    for p in P:
        if p not in av: base.append([-pn[p]])
    inc={x:[p for p in av if x in p] for x in V}
    for x in V:
        for p,q in itertools.combinations(inc[x],2): base.append([-pn[p],-pn[q]])
    for p in av:
        for u in dual[p]:
            if u in zero: continue
            base.append([-pn[p]]+[pn[q] for q in inc[u] if rank[u]==min(rank[q[0]],rank[q[1]])])
    base.append([pn[p] for p in av])
    for k in range(1,9):
        cn=CardEnc.atmost([pn[p] for p in P],k,top_id=len(P)).clauses
        with Glucose4(bootstrap_with=base+cn) as s:
            if s.solve():
                m=set(s.get_model()); return [p for p in av if pn[p] in m]
    return None
it=0;t0=time.time();from collections import Counter;typ=Counter();certs=[]
while M.solve():
    m=set(M.get_model())
    rank=[sum(1 for y in V if y!=x and O[y,x] in m) for x in V]
    zero={x for x in V if Zv[x] in m}
    W=[x for x in V if x not in zero]
    # G[W] disconnected or single vertex: C[W] complete bipartite
    seen={W[0]};st=[W[0]]
    while st:
        x=st.pop()
        for y in W:
            if y not in seen and not adj(x,y): seen.add(y);st.append(y)
    if len(W)==1 or len(seen)<len(W):
        im={frozenset(a[x] for x in W) for a in auts}
        for I in im: M.add_clause([Zv[x] if x in I else -Zv[x] for x in V])
        typ['disc',len(W)]+=1; continue
    F=find(rank,zero)
    if F is None:
        print('NO ORDER CERT', rank, zero, it, flush=True); break
    F=[p if rank[p[0]]<rank[p[1]] else p[::-1] for p in F]
    S={s for s,_ in F}
    zu={u for p in F for u in dual[tuple(sorted(p))]}-S
    cl=set()
    for a in auts:
        # certificate applies when all s<=t, zu zero, first s nonzero; 
        b=[-O[a[s],a[t]] for s,t in F]+[-Zv[a[u]] for u in zu]+[Zv[a[F[0][0]]]]
        cl.add(tuple(sorted(b)))
    for b in cl: M.add_clause(list(b))
    typ[len(F),len(zu)]+=1; certs.append((F,sorted(zu),len(cl))); it+=1
    if it%20==0: print(it,time.time()-t0,typ,flush=True)
else: print('UNSAT: all orders have certificates')
print(it,time.time()-t0,typ)
for c in certs: print(c)
