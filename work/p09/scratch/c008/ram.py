# R(T_n,C_m)=2n-1 : lazy SAT, N=2n-1 ; red edges = true
import sys,itertools,time,networkx as nx
from pysat.solvers import Cadical153,Glucose4
m,n,lim=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]);N=2*n-1
ix={};
for i,(a,b) in enumerate(itertools.combinations(range(N),2),1): ix[a,b]=ix[b,a]=i
def cyc(adj,m):
    out=[]
    for s in range(N):
        path=[s];on={s}
        def rec():
            if len(out)>=40:return
            u=path[-1]
            if len(path)==m:
                if s in adj[u] and path[1]<u: out.append(path[:])
                return
            for w in adj[u]:
                if w>s and w not in on:
                    path.append(w);on.add(w);rec();path.pop();on.discard(w)
                    if len(out)>=40*(s+1)//N+1:return
        rec()
    return out
def tree(adj,T,order,par):
    out=[]
    import random
    for r in range(N):
        im={}
        def rec(i):
            if i==len(order): return True
            v=order[i]
            c=list(range(N)) if i==0 else list(adj[im[par[v]]])
            if i==0:c=[r]
            random.shuffle(c)
            for w in c:
                if w not in im.values():
                    im[v]=w
                    if len(adj[w])>=T.degree(v) and rec(i+1): return True
                    del im[v]
            return False
        if rec(0): out.append(dict(im))
    return out
for T in nx.nonisomorphic_trees(n):
    t0=time.time();S=Glucose4();[S.add_clause([i,-i]) for i in range(1,N*(N-1)//2+1)];root=max(T,key=T.degree);order=[root]+[b for a,b in nx.bfs_edges(T,root)];par={b:a for a,b in nx.bfs_edges(T,root)}
    res='timeout';it=0
    while time.time()-t0<lim:
        it+=1
        if not S.solve(): res='UNSAT ok';break
        M=S.get_model();M+=[-1]*(N*N);R=[set() for _ in range(N)];B=[set() for _ in range(N)]
        for a,b in itertools.combinations(range(N),2):
            (R if M[ix[a,b]-1]>0 else B)[a].add(b);(R if M[ix[a,b]-1]>0 else B)[b].add(a)
        c=cyc(B,m);t=tree(R,T,order,par)
        if not c and not t: res='COUNTEREXAMPLE '+str(sorted(e for e in itertools.combinations(range(N),2) if e[1] in B[e[0]]));break
        for p in c:S.add_clause([ix[p[i],p[(i+1)%m]] for i in range(m)])
        for f in t:S.add_clause([-ix[f[a],f[b]] for a,b in T.edges])
    print(m,n,'deg',sorted(d for _,d in T.degree)[::-1],res,it,round(time.time()-t0,1),flush=True)
