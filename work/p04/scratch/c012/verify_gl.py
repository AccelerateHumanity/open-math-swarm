# Independent brute-force check (path enumeration) of a counterexample to the catalogue reading
# of Conjecture A.5 (arXiv 2608.30945): one path per terminal of T', no pre-terminal convention.
import itertools, sys
def parse(caps, edges, k):
    E=set()
    for e in edges.split():
        a,b=e.split('->'); E.add((int(a),int(b)))
    return dict(enumerate(caps)), E
def paths(V,E,T,v,target,INT):
    # simple directed paths from v to target; internal vertices nonterminals (INT=0) or not in Tp handled by caller
    out=[]
    def dfs(path):
        u=path[-1]
        for (a,b) in E:
            if a!=u or b in path: continue
            if b==target: out.append(path+[b]); continue
            if b in T and not INT: continue
            dfs(path+[b])
    dfs([v]); return out
def locconn(V,E,T,v,Tp,INT,conv):
    if conv and any((v,t) in E for t in Tp): return True
    Ts=list(Tp)
    if INT: allowedT=None
    P=[[p for p in paths(V,E,T,v,t,INT) if not any(x in Tp for x in p[1:-1])] for t in Ts]
    def rec(i,used):
        if i==len(Ts): return True
        for p in P[i]:
            s=set(p[1:-1])
            if s & used: continue
            if any(x in Ts for x in p[1:-1]): continue
            # endpoints of other paths must not be internal
            if rec(i+1, used|s|{p[-1]}): return True
        return False
    return rec(0,set())
def cond(V,E,T,c,INT,conv):
    NT=[v for v in V if v not in T]
    for r in range(1,len(T)+1):
        for Tp in itertools.combinations(sorted(T),r):
            if sum(1 for v in NT if locconn(V,E,T,v,Tp,INT,conv)) < sum(c[t] for t in Tp): return False
    return True
def contract(V,E,T,c,p,t):
    E2=set()
    for (a,b) in E:
        a2=t if a==p else a; b2=t if b==p else b
        if a2!=b2: E2.add((a2,b2))
    c2=dict(c); c2[t]-=1
    return [x for x in V if x!=p], E2, T, c2
def check(caps,edges,INT=0,conv=False):
    k=len(caps); c,E=parse(caps,edges,k)
    V=sorted(set(range(k))|{x for e in E for x in e}); T=set(range(k))
    assert sum(caps)==len(V)-k
    print("condition holds:",cond(V,E,T,c,INT,conv))
    ok=[]
    for t in T:
        if c[t]==0:
            V2=[x for x in V if x!=t]; E2={e for e in E if t not in e}; c2={x:c[x] for x in T if x!=t}
            if cond(V2,E2,T-{t},c2,INT,conv): ok.append(('del',t))
    for p in V:
        if p in T: continue
        for t in T:
            if (p,t) in E and c[t]>=1:
                V2,E2,T2,c2=contract(V,E,T,c,p,t)
                if cond(V2,E2,T2,c2,INT,conv): ok.append(('contract',p,t))
    print("preserving moves:",ok)
check([1,2,2],"3->0 3->2 3->6 4->1 4->3 4->7 5->0 5->4 5->7 6->2 6->3 6->4 7->0 7->1 7->5",INT=0)
check([1,2,2],"3->0 3->2 3->6 4->1 4->3 4->7 5->0 5->4 5->7 6->2 6->3 6->4 7->0 7->1 7->5",INT=1)
check([1,2,2],"3->0 3->2 3->6 4->1 4->3 4->7 5->0 5->4 5->7 6->2 6->3 6->4 7->0 7->1 7->5",INT=0,conv=True)
check([1,1,1,2],"4->2 4->5 4->6 4->8 5->0 5->1 5->3 5->6 6->0 6->3 6->5 6->8 7->4 7->5 7->6 7->8 8->1 8->2 8->4 8->6",INT=1)
