"""Checks the identities and inequalities of the write-up on connected bipartite graphs."""
import random, itertools, sys
from collections import deque
from fractions import Fraction as F
def bfs(adj,s):
    D=[-1]*len(adj);D[s]=0;q=deque([s])
    while q:
        w=q.popleft()
        for z in adj[w]:
            if D[z]<0:D[z]=D[w]+1;q.append(z)
    return D
def check(n,adj):
    D=[bfs(adj,s) for s in range(n)]
    if min(D[0])<0: return None
    N=lambda x,u:sum(D[y][x]<D[y][u] for y in range(n))
    nn=[[N(x,u) for u in range(n)] for x in range(n)]
    edges=[(u,v) for u in range(n) for v in adj[u] if u<v]; E=len(edges)
    esp=sum(nn[x][u]+nn[x][v] for u,v in edges for x in range(n) if x not in(u,v))
    side=[D[0][x]%2 for x in range(n)]; deg=[len(z) for z in adj]
    size=[side.count(0),side.count(1)]
    T=2*E*E+n*n*E-n*sum(d*d for d in deg)-2*E
    tot=0
    cc=[size[1-side[x]]-deg[x] for x in range(n)]
    PAsum=[0,0]
    for y in range(n):
        a=size[side[y]];b=size[1-side[y]];c=cc[y];Dy=D[y]
        Aset=[x for x in range(n) if side[x]==side[y] and x!=y]
        W=[x for x in range(n) if side[x]!=side[y] and x not in adj[y]]
        far=[u for u in Aset if Dy[u]>=4]
        PA=PB=0;L=0
        for u in far:
            k=sum(Dy[x]<Dy[u] for x in Aset)-sum(Dy[x]>Dy[u] for x in Aset)
            PA+=deg[u]*k
            pb=sum(sum(Dy[w]<Dy[u] for w in W)-sum(Dy[w]>=Dy[v] for w in W) for v in adj[u])
            assert 4*pb<=c*c
            PB+=pb
        L=4*b*PA+a*sum(c*c-cc[u]**2 for u in far)
        assert 4*L<=9*a*a*c*c,(L,a,c)
        PAsum[side[y]]+=PA; tot+=PA+PB
    for s in (0,1):
        assert 16*size[1-s]*PAsum[s]<=9*size[s]**2*sum(cc[y]**2 for y in range(n) if side[y]==s)
    assert esp<=T+tot,(esp,T,tot)
    assert 8*(esp+2*E)<=n**4
    return esp,E
if __name__=="__main__":
    # exhaustive over all bipartite labelled a+b graphs, a+b<=7
    for n in range(2,8):
        best=0
        for a in range(1,n//2+1):
            b=n-a; P=[(i,a+j) for i in range(a) for j in range(b)]
            for m in range(1<<len(P)):
                adj=[[] for _ in range(n)]
                for k,(i,j) in enumerate(P):
                    if m>>k&1: adj[i].append(j);adj[j].append(i)
                r=check(n,adj)
                if r: best=max(best,r[0])
        q=n*n//4; print(n,best,2*q*(q-1),flush=True)
    random.seed(1);cnt=0;mx=0
    while cnt<4000:
        n=random.randint(8,22); a=random.randint(1,n-1)
        adj=[set() for _ in range(n)]
        # blow-up style: random positions on a line, join near ones of opposite sides, plus noise
        pos=[random.randint(0,random.choice([2,4,7])) for _ in range(n)];p=random.choice([0,.02,.1]);keep=random.choice([1,.9,.5])
        for i in range(a):
            for j in range(a,n):
                if (abs(pos[i]-pos[j])<=1 and random.random()<keep) or random.random()<p: adj[i].add(j);adj[j].add(i)
        r=check(n,[sorted(z) for z in adj])
        if r: cnt+=1; mx=max(mx,8*(r[0]+2*r[1])/n**4)
    print("random ok",cnt,"max 8(espr+2E)/n^4 =",mx)
    # final polynomial inequality (n=1): grid over a, M, extreme CA, CB
    mn=9
    for i in range(1,400):
        a=i/400;b=1-a
        for j in range(401):
            M=a*b*j/400
            for CA in(M*M/a,b*M):
                for CB in (M*M/b,a*M):
                    v=1/8-(2*(a*b-M)**2+M-CA-CB+(9*a*a/16/b+a/4)*CA+(9*b*b/16/a+b/4)*CB)
                    mn=min(mn,v)
    print("min slack",mn)
