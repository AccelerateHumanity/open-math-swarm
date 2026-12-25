"""Meaning review: tests the definitions of Swarm.Statement on the witness and on the degenerate case Sigma = K1."""
import itertools as I
def prod(G,H):
    n,A=G; m,B=H
    return n*m,{(u*m+i,v*m+j) for u,v in A for i,j in B}
def nb(G):
    N=[set() for _ in range(G[0])]
    for u,v in G[1]: N[u].add(v)
    return N
def isos(G,H):
    """all bijections preserving adjacency and non-adjacency (loops included)"""
    if G[0]!=H[0] or len(G[1])!=len(H[1]): return
    n=G[0];A,B=G[1],H[1];dg=[len(x) for x in nb(G)];dh=[len(x) for x in nb(H)]
    N=nb(G);order=[];seen=set()
    while len(order)<n:
        c=[v for v in range(n) if v not in seen]
        v=max(c,key=lambda v:(len(N[v]&seen),dg[v]));order.append(v);seen.add(v)
    f={};used=set()
    def go(k):
        if k==n: yield dict(f);return
        v=order[k]
        for w in range(n):
            if w in used or dg[v]!=dh[w] or ((v,v)in A)!=((w,w)in B):continue
            if all(((v,x)in A)==((w,f[x])in B) for x in order[:k]):
                f[v]=w;used.add(w);yield from go(k+1);del f[v];used.discard(w)
    yield from go(0)
def isaut(G,f):
    return len(set(f))==G[0] and all(((u,v)in G[1])==((f[u],f[v])in G[1]) for u in range(G[0]) for v in range(G[0]))
def stable(G,H):
    m=H[0];tot=bad=0
    for t in isos(prod(G,H),prod(G,H)):
        tot+=1
        s=[{t[u*m+i]//m for i in range(m)} for u in range(G[0])]
        r=[{t[u*m+i]%m for u in range(G[0])} for i in range(m)]
        if any(len(x)>1 for x in s+r) or not isaut(G,[min(x) for x in s]) or not isaut(H,[min(x) for x in r]): bad+=1
    return bad==0,tot,bad
def conn(G):
    N=nb(G);S={0};q=[0]
    while q:
        for w in N[q.pop()]-S:S.add(w);q.append(w)
    return len(S)==G[0]
bip=lambda G:any(all(c[u]!=c[v] for u,v in G[1]) for c in I.product((0,1),repeat=G[0]))
def info(G):
    N=nb(G);return dict(n=G[0],loops=sum((v,v)in G[1] for v in range(G[0])),conn=conn(G),bip=bip(G),twinfree=len(set(map(frozenset,N)))==G[0])
def graphs(n):
    P=[(i,j) for i in range(n) for j in range(i,n)]
    for m in range(1<<len(P)):
        yield n,{e for k,p in enumerate(P) if m>>k&1 for e in (p,p[::-1])}
K=lambda n:(n,{(i,j) for i in range(n) for j in range(n) if i!=j})
C=lambda n:(n,{(i,(i+s)%n) for i in range(n) for s in (1,-1)})
P4=(4,{(i,j) for i in range(4) for j in range(4) if abs(i-j)==1})
V=list(I.product((0,1),repeat=2))
D=(4,{(x,y) for x in range(4) for y in range(4) if (V[x][0]|V[y][1])&(V[y][0]|V[x][1])})
G=prod(D,K(3))
print("Gamma",info(G),"\nP4",info(P4))
print("(Gamma,K2) stable,|Aut|,noncomponentwise",stable(G,K(2)))
print("(Gamma,P4)",stable(G,P4))
# factors of P4 of order 2 (order 4: cofactor is one looped vertex, so D=P4, bipartite)
F=[X for X in graphs(2) if any(next(isos(P4,prod(Y,X)),None) for Y in graphs(2))]
print("order-2 factors of P4:",F)
# is one of them a factor of Gamma?  Cofactors on 6 vertices, filtered by degree sums
X=next(X for X in F if not bip(X));dx=[len(x) for x in nb(X)];target=sorted(len(x) for x in nb(G));cnt=hit=0
P=[(i,j) for i in range(6) for j in range(i,6)]
def rec(k,d,E):
    # rows are filled in order; row i is complete once all pairs (i,*) are decided
    global cnt,hit
    if k==21 or P[k][0]>0 and P[k][0]==P[k][1]:
        i=(P[k][0] if k<21 else 6)-1
        if d[i] not in(2,4):return
    if k==21:
        if sorted(a*b for a in d for b in dx)==target:
            cnt+=1;hit+=next(isos(G,prod((6,E),X)),None) is not None
        return
    i,j=P[k];rec(k+1,d,E)
    e=d[:];e[i]+=1
    if i!=j:e[j]+=1
    if max(e)<=4: rec(k+1,e,E|{(i,j),(j,i)})
rec(0,[0]*6,set());print("cofactors tried",cnt,"hits",hit,"(0 = coprime)")
# K2 (the bipartite factor of P4) is no factor of Gamma because Gamma is not bipartite
K1=(1,set())
print("K1",info(K1),"C5",info(C(5)))
print("(C5,K2)",stable(C(5),K(2)),"(C5,K1)",stable(C(5),K1))
