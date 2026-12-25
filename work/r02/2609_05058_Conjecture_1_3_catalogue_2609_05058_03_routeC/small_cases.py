"""Finite cases: independence of the products w_u.w_v (uv in F) for F = complement graph.
Full rank mod P for one W proves generic independence in characteristic 0."""
import random, itertools, sys
import networkx as nx
P=2**31-1
def rank(rows):
    piv={}
    for row in rows:
        row=row[:]
        for c,pr in piv.items():
            if row[c]:
                f=row[c]; row=[(x-f*y)%P for x,y in zip(row,pr)]
        c=next((i for i,x in enumerate(row) if x),None)
        if c is None: continue
        inv=pow(row[c],-1,P); piv[c]=[x*inv%P for x in row]
    return len(piv)
def indep(edges,r):
    vs={v for e in edges for v in e}
    for _ in range(3):
        w={v:[random.randrange(P) for _ in range(r)] for v in vs}
        rows=[[(w[u][i]*w[v][j]+(w[u][j]*w[v][i] if i!=j else 0))%P for i in range(r) for j in range(i,r)] for u,v in edges]
        if rank(rows)==len(edges): return True
    return False
def rmin(m):
    r=0
    while r*(r+1)//2<m: r+=1
    return r
def cert1(n,E):
    """canonical form of a cubic graph: per component, the least BFS code over all starts
    (root and ordered first arc) where neighbours are explored by a refined colour, all ties branched"""
    adj=[[] for _ in range(n)]
    for u,v in E: adj[u].append(v); adj[v].append(u)
    col=[0]*n
    while True:
        sig=[(col[v],tuple(sorted(col[w] for w in adj[v]))) for v in range(n)]
        ids={x:i for i,x in enumerate(sorted(set(sig)))}
        new=[ids[x] for x in sig]
        if len(ids)==len(set(col)): break
        col=new
    # individualisation-refinement, all branches
    best=None; st=[col]
    while st:
        c=st.pop()
        while True:
            sig=[(c[v],tuple(sorted(c[w] for w in adj[v]))) for v in range(n)]
            ids={x:i for i,x in enumerate(sorted(set(sig)))}
            k=len(set(c)); c=[ids[x] for x in sig]
            if len(ids)==k: break
        if k==n:
            code=tuple(sorted((min(c[u],c[v]),max(c[u],c[v])) for u,v in E))
            if best is None or code<best: best=code
            continue
        cells={}
        for v in range(n): cells.setdefault(c[v],[]).append(v)
        x=min(k for k in cells if len(cells[k])>1)
        for v in cells[x]:
            d=[2*y for y in c]; d[v]-=1; st.append(d)
    return best
def cert(n,E):
    """sorted list of the canonical forms of the components"""
    G=nx.Graph(list(E)); out=[]
    for comp in nx.connected_components(G):
        ix={v:i for i,v in enumerate(sorted(comp))}
        out.append((len(ix),cert1(len(ix),[(ix[u],ix[v]) for u,v in E if u in ix])))
    return tuple(sorted(out))
def regular(n,D):
    """all D-regular graphs on n vertices up to isomorphism: closure under 2-switches
    (the realisations of a degree sequence are connected under 2-switches)"""
    s=frozenset(tuple(sorted(e)) for e in nx.random_regular_graph(D,n,seed=1).edges())
    seen={cert(n,s):s}; st=[s]
    while st:
        E=st.pop()
        for (a,b),(c,d) in itertools.combinations(E,2):
            if len({a,b,c,d})<4: continue
            for x,y in (((a,c),(b,d)),((a,d),(b,c))):
                x=tuple(sorted(x));y=tuple(sorted(y))
                if x in E or y in E: continue
                N=(E-{(a,b),(c,d)})|{x,y}; k=cert(n,N)
                if k not in seen: seen[k]=N; st.append(N)
    return list(seen.values())
# (1) all graphs with max degree <=2 and at most 6 edges: disjoint unions of paths and cycles
def parts(m,mx):
    if m==0: yield []; return
    for k in range(min(m,mx),0,-1):
        for t in ('P','C') if k>=3 else ('P',):
            for rest in parts(m-k,k):
                if rest and rest[0]==(k,'P') and t=='C': continue
                yield [(k,t)]+rest
def build(ps):
    E=[];o=0
    for k,t in ps:
        if t=='P': E+=[(o+i,o+i+1) for i in range(k)]; o+=k+1
        else: E+=[(o+i,o+(i+1)%k) for i in range(k)]; o+=k
    return E
cnt=0
for m in range(1,11):
    for ps in parts(m,m):
        cnt+=1
        if not indep(build(ps),rmin(m)): print("FAIL deg2",ps)
print("max degree <=2, 1..10 edges:",cnt,"graphs checked")
for n in (10,12,14):
    L=regular(n,3); r=rmin(3*n//2)
    bad=[E for E in L if not indep(list(E),r)]
    print("cubic n",n,"r",r,"graphs",len(L),"failures",len(bad),flush=True)
# (control) K_{3,3} has 9 edges, r=4: must fail
print("control K33 r=4 independent?",indep([(i,3+j) for i in range(3) for j in range(3)],4))
