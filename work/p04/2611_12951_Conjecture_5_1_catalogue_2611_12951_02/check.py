# Sanity test: bipartite Eulerian digraphs with delta=3 glued from two-way paths, one-way blocks and trees.
# Reports max of avec - 2n/(delta+1); the proof predicts a bounded value.
import random
from collections import deque
def ecc(adj,v):
    d={v:0};q=deque([v]);m=0
    while q:
        x=q.popleft()
        for y in adj[x]:
            if y not in d: d[y]=d[x]+1;m=d[y];q.append(y)
    assert len(d)==len(adj); return m
def test(adj):
    n=len(adj);ind=[0]*n
    for x in range(n):
        for y in adj[x]: ind[y]+=1
    assert all(ind[x]==len(adj[x]) for x in range(n))
    dl=min(map(len,adj)); return n,dl,sum(ecc(adj,v) for v in range(n))/n-2*n/(dl+1)
def build(rng,dl,pieces):
    adj=[];layerends=[]
    def new(k):
        r=list(range(len(adj),len(adj)+k)); adj.extend(set() for _ in r); return r
    def two(a,b):
        for x in a:
            for y in b: adj[x].add(y);adj[y].add(x)
    attach=[]
    for _ in range(pieces):
        kind=rng.random()
        if kind<.6 or not attach:   # two-way path
            L=rng.randint(4,24); lo=dl//2; hi=dl-lo; lo2=max(1,rng.choice([lo,1]));hi2=dl-lo2
            sz=[1,dl]+[ [lo2,lo2,hi2,hi2][i%4] for i in range(L)]+[dl,dl]
            ls=[new(s) for s in sz]
            for a,b in zip(ls,ls[1:]): two(a,b)
            root=ls[0]; at=[l[0] for l in ls]
        else:                       # cyclic chain of the paper's blocks
            k=rng.randint(2,7);A=[];B=[]
            at=[]
            for i in range(k):
                X=new(dl+1);Y=new(dl+1);two(X,Y);a,c=X[:2];b,d=Y[:2]
                adj[a].discard(b);adj[b].discard(c);adj[c].discard(d);adj[d].discard(a);adj[b].discard(a)
                A.append(a);B.append(b);at+=[a,b,c,d]
            for i in range(k): adj[B[i]].add(A[(i+1)%k])
            root=[A[0]]
        if attach:                  # join by a two-way edge to a random older vertex
            u=rng.choice(attach); two([u],[root[0]])
        attach+=at
    return [list(s) for s in adj]
rng=random.Random(1);best={}
for t in range(3000):
    dl=rng.choice([3,3,3,4,5]);adj=build(rng,dl,rng.randint(1,6));n,d,e=test(adj)
    if d>=3: best[d]=max(best.get(d,(-99,)),(e,n))
print(best)
