# Independent referee check. Induction: if M(n-1,k)=F(n-1,k), an H on n vertices with F(n,k)+t edges
# has min degree >= t+1 (deleting a vertex of degree <=t would beat M(n-1,k)).
import sys,time,random
from math import comb
from itertools import combinations as C
from pysat.solvers import Cadical153
from pysat.card import CardEnc,EncType
def F(n,k): return comb(k+1,2)+n-k-1
def core2(adj,S):
    S=set(S); ch=True
    while ch:
        ch=False
        for v in list(S):
            if len(adj[v]&S)<2: S.discard(v); ch=True
    return S
def ok(n,k,E):   # brute force, separate from the encoding
    adj=[set() for _ in range(n)]
    for a,b in E: adj[a].add(b); adj[b].add(a)
    return not any(all(len(adj[v]&set(S))>=2 for v in S) for S in C(range(n),k+2))
def solve(n,k,m,md):
    top=0; e={}
    for a,b in C(range(n),2):
        top+=1; e[a,b]=e[b,a]=top
    ev=[e[p] for p in C(range(n),2)]
    s=Cadical153()
    def card(l,b):
        nonlocal top
        if b<=0:return
        c=CardEnc.atleast(l,b,top_id=top,encoding=EncType.totalizer); top=max(top,c.nv)
        for x in c.clauses:s.add_clause(x)
    card(ev,m)
    if md: 
        for v in range(n): card([e[v,u] for u in range(n) if u!=v],md)
    for S in C(range(n),k+2):
        sel=[]
        for v in S:
            top+=1; sel.append(top)
            for a,b in C([u for u in S if u!=v],2): s.add_clause([-top,-e[v,a],-e[v,b]])
        s.add_clause(sel)
    # row i >=lex row j (columns i,j dropped), all i<j : satisfied by lex-greatest labelling
    for i,j in C(range(n),2):
        prev=None
        for c in range(n):
            if c in(i,j):continue
            x,y=e[i,c],e[j,c]; pre=[] if prev is None else [-prev]
            s.add_clause(pre+[x,-y])
            top+=1
            s.add_clause(pre+[-x,-y,top]); s.add_clause(pre+[x,y,top]); prev=top
    r=s.solve()
    if r:
        M=set(x for x in s.get_model() if x>0); E=[p for p in C(range(n),2) if e[p] in M]
        assert len(E)>=m and ok(n,k,E); return E
    return None
kk=int(sys.argv[1]); 
for n in range(kk+2,2*kk+2):
    t=time.time(); f=F(n,kk)
    H=[p for p in C(range(kk+1),2)]+[(0,v) for v in range(kk+1,n)]
    assert ok(n,kk,H) and len(H)==f
    if n<=2*kk:
        r=solve(n,kk,f+1,2); print(kk,n,'M=F' if r is None else ('BIGGER',r),round(time.time()-t,1),flush=True)
    else:
        if kk>=3:
            cyc=list(range(kk+1,n)); H=[p for p in C(range(kk+1),2)]+[(cyc[i],cyc[(i+1)%kk]) for i in range(kk)]+[(0,cyc[0])]
            assert len(H)==f+1 and ok(n,kk,H)
        else: assert solve(n,kk,f+1,0)
        r=solve(n,kk,f+2,3); print(kk,n,'M=F+1' if r is None else ('BIGGER',r),round(time.time()-t,1),flush=True)
