# Waite-Aydin fixed-part conjecture: search for T-free bipartite graphs above the bound (lazy SAT), small trees not covered by sigma condition
import networkx as nx,itertools,sys,time,random
from pysat.solvers import Cadical153
from pysat.card import CardEnc,EncType
def info(T):
    c=nx.bipartite.color(T);P=[[v for v in T if c[v]==i] for i in(0,1)];P.sort(key=len);B,A=P
    s=max(sum(all(T.degree(z)==1 for z in T[y] if z!=x) for y in T[x]) for x in B)
    return len(A),len(B),s
def embed(adj,V,T):
    root=max(T,key=T.degree);E=list(nx.bfs_edges(T,root));order=[root]+[b for _,b in E];par={b:a for a,b in E};out=[]
    for r in V:
        im={root:r};cnt=[0]
        def rec(i):
            if i==len(order):return True
            cnt[0]+=1
            L=list(adj[im[par[order[i]]]]);random.shuffle(L);v=order[i]
            for w in L:
                if w in im.values() or len(adj[w])<T.degree(v):continue
                im[v]=w
                if rec(i+1):return True
                del im[v]
            return False
        if len(adj[r])>=T.degree(root) and rec(1):out.append(dict(im))
    return out
def test(T,m,n,tl):
    a,b,_=info(T);bd=(b-1)*n+((a-b) if a>=2*b-1 else b-1)*m
    if bd>=m*n:return None
    x=lambda i,j:i*n+j+1
    S=Cadical153();c=CardEnc.atleast(list(range(1,m*n+1)),bd+1,encoding=EncType.seqcounter)
    for k in c.clauses:S.add_clause(k)
    t=c.nv
    t0=time.time()
    while time.time()-t0<tl:
        if not S.solve():return 'ok'
        M=S.get_model();adj={v:set() for v in range(m+n)}
        for i in range(m):
            for j in range(n):
                if M[x(i,j)-1]>0:adj[i].add(m+j);adj[m+j].add(i)
        f=embed(adj,range(m+n),T)
        if not f:return ('COUNTEREXAMPLE',bd,sorted((i,j-m) for i in range(m) for j in adj[i]))
        for im in f:
            for _ in range(6):   # symmetric copies under random row/column permutations
                p=list(range(m));q=list(range(n))
                if _:random.shuffle(p);random.shuffle(q)
                S.add_clause([-x(p[min(im[u],im[v])],q[max(im[u],im[v])-m]) for u,v in T.edges])
    return 'timeout'
for k in (8,9):
    for T in nx.nonisomorphic_trees(k):
        a,b,s=info(T)
        if s>=min(a-b,b-1):continue
        print(k,(a,b,s),sorted(T.edges),{(m,n):r for m in range(b,7) for n in range(m,8) for r in [test(T,m,n,3)] if r and r!='ok'},flush=True)
