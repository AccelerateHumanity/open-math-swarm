# Open Problem 6.1 of arXiv 2610.17078: connectivity of sustainable / non-sustainable trees under generalized tree shifts
import sys, numpy as np, networkx as nx
from collections import deque
def canon(adj,n):
    # center-rooted AHU canonical string
    deg=[len(a) for a in adj]; leaves=[v for v in range(n) if deg[v]<=1]; rem=n; d=deg[:]
    layer=leaves; removed=[False]*n
    while rem>2:
        rem-=len(layer); nl=[]
        for v in layer:
            removed[v]=True
            for w in adj[v]:
                if not removed[w]:
                    d[w]-=1
                    if d[w]==1: nl.append(w)
        layer=nl
    centers=[v for v in range(n) if not removed[v]]
    def enc(v,p):
        return '('+''.join(sorted(enc(w,v) for w in adj[v] if w!=p))+')'
    sys.setrecursionlimit(10000)
    return min(enc(c,-1) for c in centers) if len(centers)==1 else min(enc(centers[0],-1),enc(centers[1],-1)) if False else min(enc(c,-1) for c in centers)
def lam(A): return np.linalg.eigvalsh(A)[...,-1]
def sustainable(adj,n):
    A=np.zeros((n,n));
    for v in range(n):
        for w in adj[v]: A[v,w]=1
    l0=lam(A); near=False
    for v in range(n):
        for w in adj[v]:
            if w<v: continue
            # component of v after deleting vw
            comp={v}; st=[v]
            while st:
                x=st.pop()
                for y in adj[x]:
                    if (x,y) in ((v,w),(w,v)): continue
                    if y not in comp: comp.add(y); st.append(y)
            other=[x for x in range(n) if x not in comp]
            mats=[]
            for a in comp:
                for b in other:
                    if (a,b)==(v,w): continue
                    B=A.copy(); B[v,w]=B[w,v]=0; B[a,b]=B[b,a]=1; mats.append(B)
            if not mats: return False,near
            ls=lam(np.array(mats)); mx=ls.max()
            if abs(mx-l0)<1e-9: near=True
            if mx < l0-1e-9: return False,near
    return True,near
def gts(adj,n):
    res=[]
    for v in range(n):
        # BFS from v along paths whose internal vertices have degree 2
        for w in adj[v]:
            others=[x for x in adj[v] if x!=w]
            if not others: continue
            prev,cur=v,w
            while True:
                u=cur
                if u!=v:
                    # shift N(v)\{w} from v to u
                    nadj=[set(a) for a in adj]
                    for x in others:
                        nadj[v].discard(x); nadj[x].discard(v); nadj[x].add(u); nadj[u].add(x)
                    res.append(nadj)
                if len(adj[cur])!=2: break
                nxt=[x for x in adj[cur] if x!=prev][0]; prev,cur=cur,nxt
    return res
n=int(sys.argv[1])
trees=list(nx.nonisomorphic_trees(n))
idx={}; info=[]
for T in trees:
    adj=[set(T[v]) for v in range(n)]
    c=canon(adj,n); idx[c]=len(info); info.append(adj)
N=len(info); S=[None]*N; nearcount=0
for i,adj in enumerate(info):
    s,near=sustainable(adj,n); S[i]=s; nearcount+=near
succ=[set() for _ in range(N)]
for i,adj in enumerate(info):
    for nadj in gts(adj,n):
        j=idx[canon(nadj,n)]
        if j!=i: succ[i].add(j)
path=idx[canon([set(x for x in (v-1,v+1) if 0<=x<n) for v in range(n)],n)]
star=idx[canon([set(range(1,n))]+[{0} for _ in range(1,n)],n)]
# Q1: reachable from path within sustainable
seen={path}; dq=deque([path])
while dq:
    x=dq.popleft()
    for y in succ[x]:
        if S[y] and y not in seen: seen.add(y); dq.append(y)
bad1=[i for i in range(N) if S[i] and i not in seen]
pred=[set() for _ in range(N)]
for i in range(N):
    for j in succ[i]: pred[j].add(i)
seen2={star}; dq=deque([star])
while dq:
    x=dq.popleft()
    for y in pred[x]:
        if not S[y] and y not in seen2: seen2.add(y); dq.append(y)
bad2=[i for i in range(N) if not S[i] and i not in seen2]
print(f"n={n} trees={N} sustainable={sum(S)} near-ties={nearcount} S[path]={S[path]} S[star]={S[star]} bad1={len(bad1)} bad2={len(bad2)}",flush=True)
for b in bad1[:5]+bad2[:5]: print("  ", 'S' if S[b] else 'N', sorted(tuple(sorted((v,w))) for v in range(n) for w in info[b][v] if v<w))
