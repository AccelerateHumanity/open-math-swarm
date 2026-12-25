"""Exhaustive check with nauty geng (all d-regular simple graphs, connected or not):
f(g;d,n) for small (d,n), and all triangle-free 6-regular graphs on 15 vertices."""
import subprocess, numpy as np, networkx as nx
def girth(A):
    n=len(A); best=None
    adj=[np.flatnonzero(r) for r in A]
    for s in range(n):
        dist=[-1]*n; par=[-1]*n; dist[s]=0; q=[s]
        for u in q:
            for v in adj[u]:
                if dist[v]<0: dist[v]=dist[u]+1; par[v]=u; q.append(v)
                elif par[u]!=v:
                    c=dist[u]+dist[v]+1
                    if best is None or c<best: best=c
    return best
def run(d,n,flags=()):
    p=subprocess.Popen(["nauty-geng","-q",*flags,f"-d{d}",f"-D{d}",str(n)],stdout=subprocess.PIPE)
    f={}; c=0
    for l in p.stdout:
        A=nx.to_numpy_array(nx.from_graph6_bytes(l.strip()))
        ac=round(float(np.linalg.eigvalsh(d*np.eye(n)-A)[1]),6); g=girth(A); c+=1
        f[g]=max(f.get(g,-1),ac)
    assert p.wait()==0
    return c,dict(sorted(f.items()))
c,f=run(6,15,("-t",)); print("triangle-free d=6 n=15:",c,f,flush=True)
for d,N in ((2,12),(3,18),(4,13),(5,12),(6,12),(7,12),(8,12)):
    for n in range(d+1,N+1):
        if d*n%2: continue
        c,f=run(d,n); v=list(f.values()); m=max(v)
        ok61=all(abs(f[g]-m)>1e-6 or g==max(f) for g in f)
        ok62=all(x<=y+1e-6 for x,y in zip(v,v[1:]))
        print(d,n,c,f,"" if ok61 else "6.1 FAILS","" if ok62 else "6.2 FAILS",flush=True)
