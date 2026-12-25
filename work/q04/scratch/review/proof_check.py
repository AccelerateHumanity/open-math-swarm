# independent: DFS count of SAWs from origin, and the solution's list-extension scheme
def nbrs(u):
    d=len(u)
    for i in range(d):
        for s in (1,-1):
            v=list(u); v[i]+=s; yield tuple(v)
def dfs(d,n):
    o=(0,)*d; seen={o}
    def go(u,k):
        if k==0: return 1
        t=0
        for v in nbrs(u):
            if v not in seen:
                seen.add(v); t+=go(v,k-1); seen.remove(v)
        return t
    return go(o,n)
def lists(d,n):
    S={((0,)*d,)}
    for _ in range(n):
        S={(w,)+l for l in S for w in set(nbrs(l[0])) if w not in l}
    return len(S)
for d in range(0,4):
    print(d,[dfs(d,n) for n in range(9 if d<3 else 7)],[lists(d,n) for n in range(9 if d<3 else 7)])
