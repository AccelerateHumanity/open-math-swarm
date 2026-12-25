import itertools as I
def ham(n,req):
    N=1<<n; adj=[[v^(1<<i) for i in range(n)] for v in range(N)]
    req=set(map(frozenset,req)); deg={}
    for e in req:
        for v in e: deg[v]=deg.get(v,0)+1
    # DFS hamilton cycle from 0 containing required edges
    path=[0];seen={0}
    def ok_partial():
        return True
    def dfs():
        v=path[-1]
        if len(path)==N:
            if path[0] in adj[v]:
                cyc=set(frozenset((path[i],path[(i+1)%N])) for i in range(N))
                return req<=cyc
            return False
        # if v has required edge to unvisited vertex, must go there
        forced=[u for u in adj[v] if frozenset((u,v)) in req and u not in seen]
        cand=forced if forced else adj[v]
        for u in cand:
            if u in seen: continue
            # cannot leave v via non-required edge if v's required edges not all used
            path.append(u);seen.add(u)
            if dfs(): return True
            path.pop();seen.discard(u)
        return False
    return dfs(), path
rot=lambda v,n:((v<<1)|(v>>(n-1)))&((1<<n)-1)
for M in ([(0b001,0b011)],[(0b001,0b101)]):
    req=[]
    for (a,b) in M:
        for k in range(3): req.append((a,b)); a,b=rot(a,3),rot(b,3)
    print(req, ham(3,req))
