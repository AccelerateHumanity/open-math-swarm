"""Independent checks of the proof steps (reviewer PROOF). Pure python + networkx + sympy."""
import random, itertools, sympy as sp, networkx as nx
from collections import deque
random.seed(1)
# ---------- 1. algebra
N,k,D,H,t,n,a1,a2,a3,mu=sp.symbols('N k D H t n a1 a2 a3 mu')
Z=lambda e: sp.simplify(sp.expand(e))==0
mainL=(D/2*(k*(N-1)+D-N*D/2))*(N+1); mainR=(k*(N+1)-D)*D
assert Z((mainL-mainR).subs(N,3))
err=lambda NN:((D/2*(k*(N-1)+D-N*D/2)-30*N**2*k)*(N+1)-(k*(N+1)-D)*(D-1000*(N+1))).subs(N,NN)
assert Z(err(3)-(14920*k-4000*D))
br=k*(N+1)*(N-3)/2-D*((N-2)*(N+1)/4-1)
assert Z(mainL-mainR-D*br)
assert Z(br-(k*N*(N+1)/20-sp.Rational(5,4)*N**2*(N+1))-((k+5*N-D)*((N-2)*(N+1)/4-1)+k*N*(N-4)/5+sp.Rational(5,2)*N*(N+1)+5*N))
assert Z(1000*N*(k*N*(N+1)/20-sp.Rational(5,4)*N**2*(N+1))-30*N**2*k*(N+1)-N**2*(N+1)*(20*k-1250*N))
# Prop A final: D0 <= (N+1)(k-mu)-N(sum)+16N+7, 2t>=2(k+1-a2-a3-mu), then k-mu<=a1+a2
e=(N+1)*(k-mu)-N*(a1+a2+a3)+16*N+7-2*(k+1-a2-a3-mu)
assert Z(e-((N-1)*(k-mu)-N*(a1+a2+a3)+2*a2+2*a3+16*N+5))
assert Z(((N-1)*(a1+a2)-N*(a1+a2+a3)+2*a2+2*a3)-(-a1+a2-(N-2)*a3))
print("algebra ok")
# ---------- helpers
def dist(out,s):
    d={s:0};q=deque([s])
    while q:
        x=q.popleft()
        for y in out[x]:
            if y not in d:d[y]=d[x]+1;q.append(y)
    return d
def comps(und,K):
    seen=set(K);c=[]
    for v in und:
        if v in seen: continue
        q=[v];seen.add(v);cur={v}
        while q:
            x=q.pop()
            for y in und[x]:
                if y not in seen:seen.add(y);cur.add(y);q.append(y)
        c.append(cur)
    return c
def iscut(out,und,K):
    if any(b not in out[a] for a in K for b in K if a!=b): return False
    return all(und[u]&c for c in comps(und,K) for u in K)
# ---------- 2. layer lemma with equality case, exhaustively for n<=4, random/structured beyond
def layer_test(out):
    V=range(len(out)); inn=[set() for _ in V]
    for x in V:
        for y in out[x]: inn[y].add(x)
    if any(len(out[x])!=len(inn[x]) for x in V): return None
    if len(dist(out,0))<len(out): return None   # balanced: reachability implies strong
    und={x:out[x]|inn[x] for x in V}; NN=min(len(o) for o in out)+1; eq=0
    for w in V:
        d=dist(out,w); e=max(d.values()); L=[{x for x in V if d[x]==i} for i in range(e+2)]
        for s in range(1,e+1):
            T=len(L[s-1])+len(L[s])+len(L[s+1]); assert T>=NN
            if T==NN:
                eq+=1; assert iscut(out,und,L[s])
                for c in comps(und,L[s]): assert len({d[x]>s for x in c})==1
    return eq
cnt=eqs=0
for nn in range(1,5):
    pr=[(a,b) for a in range(nn) for b in range(nn) if a!=b]
    for m in range(1<<len(pr)):
        out=[set() for _ in range(nn)]
        for i,(a,b) in enumerate(pr):
            if m>>i&1: out[a].add(b)
        r=layer_test(out)
        if r is not None: cnt+=1;eqs+=r
print("exhaustive n<=4: strong balanced digraphs",cnt,"tight levels",eqs)
def rnd(nn):
    out=[set() for _ in range(nn)]
    for _ in range(random.randint(2,3*nn)):
        c=random.sample(range(nn),random.randint(2,min(nn,6)))
        ar=list(zip(c,c[1:]+c[:1]))
        if all(b not in out[a] for a,b in ar):
            for a,b in ar: out[a].add(b)
    return out
def chain():
    # blocks fully joined to the next one, clique or directed-cycle inside; balanced
    out=[];prev=[]
    for _ in range(random.randint(3,9)):
        s=random.choice([1,1,1,2,3]); B=list(range(len(out),len(out)+s)); out+= [set() for _ in B]
        cyc= s==3 and random.random()<.5
        for i,a in enumerate(B):
            for j,b in enumerate(B):
                if a!=b and (not cyc or j==(i+1)%3): out[a].add(b)
        for a in prev:
            for b in B: out[a].add(b);out[b].add(a)
        prev=B
    return out
c=eqs=0
for i in range(30000):
    r=layer_test(rnd(random.randint(5,10)) if i%2 else chain())
    if r is not None:c+=1;eqs+=r
print("random/structured:",c,"tight levels",eqs)
# ---------- 3. nesting lemma, all connected graphs on <=6 vertices, random bad sets
tests=trip=0
for G in nx.graph_atlas_g():
    if not 3<=len(G)<=6 or not nx.is_connected(G): continue
    und={v:set(G[v]) for v in G}; V=list(G)
    cuts=[set(K) for r in range(len(V)+1) for K in itertools.combinations(V,r) if iscut(und,und,K)]
    cp=[comps(und,K) for K in cuts]; allp=[(a,b) for a in V for b in V]
    for _ in range(40):
        bad=random.sample(allp,random.randint(1,min(6,len(allp))))
        Sm=[]
        for K,cs in zip(cuts,cp):
            big=[c for c in cs if any(a in c and b in c for a,b in bad)]
            if not big: break
            Sm.append(set().union(*[c for c in cs if c not in big]))
        else:
            tests+=1
            for i in range(len(cuts)):
                for j in range(i):
                    A,B=Sm[i],Sm[j]
                    if A and B:
                        trip+=1
                        assert A<B or B<A or (not A&B and not A&cuts[j] and not B&cuts[i])
print("nesting:",tests,"configurations",trip,"cut pairs")
# ---------- 4. Props A, B and the theorem on long examples where D0 >= 24N+2
def tree(legs,delta):
    """spider: legs of blocks 1,1,delta-1 repeated, clique ends; all arcs two-way"""
    out=[set()]
    def add(prev,s):
        B=list(range(len(out),len(out)+s));out.extend(set() for _ in B)
        for a in B:
            for b in B:
                if a!=b: out[a].add(b)
            for p in prev: out[a].add(p);out[p].add(a)
        return B
    for L in legs:
        p=[0]
        for i in range(L): p=add(p,[1,delta-1,1][i%3])
        add(p,delta+1)
    return out
act=0;minslack=None
for delta in (2,3,4):
  for _ in range(14):
    NN=delta+1
    base=random.randint(30,60)*NN; r=random.random()
    legs=[base,random.randint(base//2,base)]
    if r<.7: legs+= [random.randint(1,max(2,base//(3 if r<.4 else 12)))]
    out=tree(legs,delta); assert min(map(len,out))>=2
    dl=min(map(len,out)); NN=dl+1; nn=len(out)
    Dm=[dist(out,v) for v in range(nn)]; ecc=[max(x.values()) for x in Dm]; kk=max(ecc)
    D0=kk*(NN+1)-3*nn; assert D0<=kk+5*NN
    assert sum(ecc)/nn<=3*nn/(dl+2)+1000
    T=(D0-24*NN)//2
    if T<1: continue
    act+=1; und={v:out[v] for v in range(nn)}
    for tt in {1,2,T//2 or 1,T}|set(range(1,T,max(1,T//25))):
        g=sum(x<=kk-tt for x in ecc); sl=3*g-(kk*(NN-1)+D0-2*tt*NN-13*NN); assert sl>=0
        minslack=sl if minslack is None else min(minslack,sl)
    # Prop A at t=T : search a crossing single-vertex or block cut
    bad=[(a,b) for a in range(nn) for b in range(nn) if Dm[a][b]>kk-T]
    ok=False
    for v in range(nn):
        cs=comps(und,{v})
        if len(cs)<2 : continue
        w={x:i for i,c in enumerate(cs) for x in c}
        if all(a==v or b==v or w[a]!=w[b] for a,b in bad): ok=True;break
    assert ok
print("Props A,B: active long examples",act,"min slack in B",minslack)
