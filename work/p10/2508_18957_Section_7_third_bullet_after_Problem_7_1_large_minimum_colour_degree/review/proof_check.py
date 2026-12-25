"""Independent check of the counterexample (review part PROOF). No code shared with verify.py.
A: build the whole graph from the definition for k=0,1; check simplicity, colour degrees and part structure.
B: one gadget with all of S in class 0, every class-count vector of P,Q,W (vertices in a part are twins), k=0..6.
C: k=0, whole 147-vertex graph: SAT with every majority condition written out edge by edge.
D: controls: the same tests with a gadget weight or S changed must find solutions."""
from itertools import combinations, product
from math import comb
def params(k): return 2*k+1, 2*k+1, 2*k+2, 2*k+3
def build(k, nbase=None):
    p,q,w,s = params(k); n = nbase or 3*s-2
    E = {}; cnt = n
    def add(X,Y,c):
        for x in X:
            for y in Y:
                e=(min(x,y),max(x,y)); assert x!=y and e not in E; E[e]=c
    for S in combinations(range(n), s):
        P=range(cnt,cnt+p); Q=range(cnt+p,cnt+p+q); W=range(cnt+p+q,cnt+p+q+w); cnt+=p+q+w
        add(P,Q,0); add(P,W,0); add(W,S,0); add(Q,W,1); add(P,S,1); add(Q,S,1)
    N=[[[] for _ in range(cnt)] for _ in range(2)]
    for (x,y),c in E.items(): N[c][x].append(y); N[c][y].append(x)
    return n,cnt,E,N
for k in (0,1):
    n,cnt,E,N=build(k); p,q,w,s=params(k)
    assert cnt==n+comb(n,s)*(p+q+w)
    print("A k=%d: |V|=%d |E|=%d min red deg=%d min blue deg=%d max deg=%d"%(k,cnt,len(E),
      min(map(len,N[0])),min(map(len,N[1])),max(len(a)+len(b) for a,b in zip(*N))))
def comps(m): return [(a,b,m-a-b) for a in range(m+1) for b in range(m-a+1)]
def gadget(p,q,w,svec):
    good=lambda own,tot,x: 2*own[x]<=tot
    sols=0
    s=sum(svec); add=lambda u,v:tuple(a+b for a,b in zip(u,v))
    for P,Q in product(comps(p),comps(q)):
        for W in comps(w):
            ok=True
            for X,R,B in ((P,add(Q,W),svec),(Q,P,add(W,svec)),(W,add(P,svec),Q)):
                if any(X[x] and not(good(R,sum(R),x) and good(B,sum(B),x)) for x in range(3)): ok=False;break
            sols+=ok
    return sols
for k in range(7):
    p,q,w,s=params(k); print("B k=%d (p,q,w,s)=%s: count vectors allowed ="%(k,(p,q,w,s)),gadget(p,q,w,(s,0,0)))
print("D S split s-1,1,0, k=0..3:",[gadget(*params(k)[:3],(2*k+2,1,0)) for k in range(4)])
print("D w=q instead of q+1, k=0..3:",[gadget(2*k+1,2*k+1,2*k+1,(2*k+3,0,0)) for k in range(4)])
print("D p even (2k+2), w=q+1, k=0..3:",[gadget(2*k+2,2*k+1,2*k+2,(2*k+3,0,0)) for k in range(4)])
from pysat.solvers import Cadical153
from pysat.card import CardEnc
def sat(k,nbase=None):
    n,cnt,E,N=build(k,nbase); var=lambda v,x:3*v+x+1; top=3*cnt; cl=[]
    for v in range(cnt):
        cl.append([var(v,x) for x in range(3)]); cl+=[[-var(v,x),-var(v,y)] for x,y in ((0,1),(0,2),(1,2))]
        for c in range(2):
            d=len(N[c][v])
            for x in range(3):
                enc=CardEnc.atmost([var(u,x) for u in N[c][v]],d//2,top_id=top,encoding=1)
                top=max(top,enc.nv); cl+=[[-var(v,x)]+C for C in enc.clauses]
    with Cadical153(bootstrap_with=cl) as S:
        r=S.solve()
        if r:
            M=set(l for l in S.get_model() if l>0); f=[next(x for x in range(3) if var(v,x) in M) for v in range(cnt)]
            assert all(2*sum(f[u]==f[v] for u in N[c][v])<=len(N[c][v]) for c in range(2) for v in range(cnt))
        return cnt,r
print("C k=0 whole graph (vertices, satisfiable):",sat(0))
print("D k=0 with only 6 base vertices:",sat(0,6))
