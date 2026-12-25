# All labelled graphs on n<=5 vertices, 3 strategies: deterministic orbits
# (every argmax a singleton) of synchronous plurality best response; record cycle lengths.
import itertools,collections
K=3; cnt=collections.Counter()
for n in range(2,6):
    P=list(itertools.combinations(range(n),2)); S=list(itertools.product(range(K),repeat=n))
    for m in range(1<<len(P)):
        N=[[] for _ in range(n)]
        for i,(a,b) in enumerate(P):
            if m>>i&1: N[a].append(b);N[b].append(a)
        if any(not x for x in N): continue   # isolated vertex: argmax is never a singleton
        f={}
        for u in S:
            r=[]
            for v in range(n):
                w=[0]*K
                for x in N[v]: w[u[x]]+=1
                M=max(w)
                if w.count(M)>1: break
                r.append(w.index(M))
            else: f[u]=tuple(r)
        done=set()
        for u in f:
            path={};x=u
            while x in f and x not in done and x not in path: path[x]=len(path); x=f[x]
            if x in path: cnt[len(path)-path[x]]+=1
            done|=set(path)
print(dict(cnt))
