"""Independent recheck (PROOF part): full e-expansion through a tree DP over p-basis with Newton's
identities, connected-partition types by a set DP, the closed formula, the Lean table, and the
interval-arrangement check. Uses no code from the author's files."""
import re, sys, os
from functools import lru_cache
from fractions import Fraction
from collections import defaultdict
def pmul(f,g):
    r=defaultdict(int)
    for a,x in f.items():
        for b,y in g.items(): r[tuple(sorted(a+b))]+=x*y
    return {k:v for k,v in r.items() if v}
P=[None]
def newton(N):               # p_m as polynomial in e_1, e_2, ...
    while len(P)<=N:
        m=len(P); r=defaultdict(int); r[(m,)]+=(-1)**(m-1)*m
        for i in range(1,m):
            for k,v in P[m-i].items(): r[tuple(sorted(k+(i,)))]+=(-1)**(i-1)*v
        P.append({k:v for k,v in r.items() if v})
def children(n,E):
    adj=[[] for _ in range(n)]
    for a,b in E: adj[a].append(b); adj[b].append(a)
    order=[0]; par=[-1]*n
    for v in order:
        for w in adj[v]:
            if w!=par[v]: par[w]=v; order.append(w)
    assert len(order)==n and len(E)==n-1
    return adj,par,order
def expansion(n,E):          # X_T = sum_{S subset E} (-1)^{|S|} p_{type S}
    newton(n); adj,par,order=children(n,E)
    st=[{1:{():1}} for _ in range(n)]
    def close(d):
        r=defaultdict(int)
        for m,f in d.items():
            for k,v in pmul(f,P[m]).items(): r[k]+=v
        return {k:v for k,v in r.items() if v}
    for v in reversed(order[1:]):
        u=par[v]; new=defaultdict(lambda:defaultdict(int)); c=close(st[v])
        for m,f in st[u].items():
            for k,x in pmul(f,c).items(): new[m][k]+=x
            for m2,g in st[v].items():
                for k,x in pmul(f,g).items(): new[m+m2][k]-=x
        st[u]={m:dict(f) for m,f in new.items()}
        st[v]=None
    return close(st[0])
def types(n,E):              # all block-size multisets of connected partitions
    adj,par,order=children(n,E); st=[{1:{()}} for _ in range(n)]
    def close(d): return {tuple(sorted(k+(m,))) for m,s in d.items() for k in s}
    for v in reversed(order[1:]):
        u=par[v]; new=defaultdict(set); c=close(st[v])
        for m,s in st[u].items():
            for a in s:
                for b in c: new[m].add(tuple(sorted(a+b)))
                for m2,t in st[v].items():
                    for b in t: new[m+m2].add(tuple(sorted(a+b)))
        st[u]=new; st[v]=None
    return close(st[0])
def parts(n,m=None):
    if m is None:m=n
    if n==0: yield (); return
    for a in range(min(n,m),0,-1):
        for r in parts(n-a,a): yield (a,)+r
def formula(n,E):
    adj,par,order=children(n,E); sz=[1]*n; col=[0]*n
    for v in order[1:]: col[v]=1-col[par[v]]
    for v in reversed(order[1:]): sz[par[v]]+=sz[v]
    f=[0,0]; good=[]
    for v in range(n):
        cs=[sz[w] for w in adj[v] if w!=par[v]]+([n-sz[v]] if v else [])
        g=all(c%2==0 for c in cs); good.append(g)
        f[col[v]]+=1-(2**len(adj[v]) if g else 0)
    B=0 if col.count(0)%2 else 1
    return (-1)**((n-3)//2)*(f[B]-f[1-B]), f[B],f[1-B],col.count(B),[v for v in range(n) if good[v]]
def par(i): return {12:10,14:12,15:12}.get(i,i-1)
E=[(par(i),i) for i in range(1,23)]
name=['p%d'%i for i in range(1,12)]+['a','p12','b','c']+['p%d'%i for i in range(13,21)]
# same tree as described in words
W=[('p%d'%i,'p%d'%(i+1)) for i in range(1,20)]+[('p11','a'),('p12','b'),('p12','c')]
assert {frozenset((name[a],name[b])) for a,b in E}=={frozenset(x) for x in W}
r=formula(23,E); print('formula c,f(B),f(A),|B|:',r[:4],'good:',[name[v] for v in r[4]])
allp=list(parts(23)); ty=types(23,E); print('partitions',len(allp),'types',len(ty), {tuple(sorted(p)) for p in allp}==ty)
# interval arrangement
@lru_cache(None)
def arr(s,l):
    if not l: return s==23
    return any((m==1 or s not in(11,13,14)) and arr(s+m,l[:i]+l[i+1:]) for i,m in enumerate(l))
print('interval arrangement for all partitions:',all(arr(0,p) for p in allp))
# Lean table, dual numbers
src=open(os.path.dirname(os.path.abspath(__file__))+'/../solution.lean').read()
t=src[src.index('def tab'):src.index('def W ')]
v=[(int(a),int(b)) for a,b in re.findall(r'\((-?\d+), (-?\d+)\)',t)]; tab=[v[3*i:3*i+3] for i in range(23)]; assert len(v)==69
mul=lambda x,y:(x[0]*y[0],x[0]*y[1]+x[1]*y[0]); pt=[(0,1),(1,0),(-1,-1)]
D=[None]*23
for i in reversed(range(23)):
    D[i]=[]
    for a in range(3):
        x=pt[a]
        for j in range(i+1,23):
            if par(j)==i: x=mul(x,tuple(sum(D[j][d][q] for d in range(3) if d!=a) for q in(0,1)))
        D[i].append(x)
print('table equals recomputation:',D==tab,'root sum',tuple(sum(D[0][a][q] for a in range(3)) for q in(0,1)))
X=expansion(23,E); neg={k:v for k,v in X.items() if v<0}
print('full expansion: coefficient',X.get((2,)*10+(3,)),'terms',len(X),'negative',len(neg),'(4,4,4,3,2^4):',X.get((2,2,2,2,3,4,4,4)))
print('sum of coeffs by length k = acyclic orientations with k sinks; total',sum(X.values()),2**22)
import networkx as nx
c=0
for n in(3,5,7,9,11):
    for T in nx.nonisomorphic_trees(n):
        e=list(T.edges()); assert formula(n,e)[0]==expansion(n,e).get(tuple(sorted((3,)+(2,)*((n-3)//2))),0); c+=1
print('formula vs expansion on',c,'trees: ok')
