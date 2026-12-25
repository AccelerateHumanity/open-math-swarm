"""Two independent face models for K4 over all 1024 pairs (rotation, signature).
A: literal transcription of the Lean definitions (states = dart x sign).
B: ribbon graph: 4 flags per edge, glued along edge sides and vertex corners; the boundary
   components are the faces, and the two sides of an edge are compared inside a component.
Also: weights by isomorphism class, by orientability, and theta / diamond rings (model B)."""
import itertools
from fractions import Fraction as F
from collections import defaultdict
def modelB(edges, rot, lam):
    # rot[v] = cyclic list of half-edges (e,end); flag (e,end,side), side 0=before,1=after in rotation
    corner={}
    for r in rot:
        for i,h in enumerate(r):
            g=r[(i+1)%len(r)]
            corner[h+(1,)]=g+(0,); corner[g+(0,)]=h+(1,)
    # untwisted band joins 'after' at one end to 'before' at the other
    def across(f):
        e,x,s=f; return (e,1-x,(1-s) if lam[e]==1 else s)
    res=[]
    for e in range(len(edges)):
        f=(e,0,0); kind='regular'; g=f
        while True:
            h=across(g)              # traverse the edge from end g[1] to end h[1]
            if g[0]==e and g!=f:
                kind='good' if g[1]==0 else 'bad'; break
            g=corner[h]
            if g==f: break
        res.append(kind)
    return res
def modelA(edges, rot, lam):
    nxt={};prv={}
    for r in rot:
        for i,h in enumerate(r):
            nxt[h]=r[(i+1)%len(r)]; prv[nxt[h]]=h
    def T(x):
        (e,a),s=x; t=s*lam[e]; h=(e,1-a); return ((nxt if t==1 else prv)[h],t)
    orb={}
    S=[((e,a),s) for e in range(len(edges)) for a in (0,1) for s in (1,-1)]
    for x in S:
        o={x};y=T(x)
        while y!=x: o.add(y); y=T(y)
        orb[x]=o
    res=[]
    for e in range(len(edges)):
        bad=any((((e,1-a),t) in orb[((e,a),s)]) for a in (0,1) for s in (1,-1) for t in (1,-1))
        good=any((((e,a),-s) in orb[((e,a),s)]) for a in (0,1) for s in (1,-1))
        assert not(bad and good)
        res.append('bad' if bad else 'good' if good else 'regular')
    return res
def halves(edges,n):
    H=[[] for _ in range(n)]
    for e,(a,b) in enumerate(edges): H[a].append((e,0)); H[b].append((e,1))
    return H
def expect(edges,n,allrot):
    H=halves(edges,n); c=defaultdict(int); N=0
    for bits in (itertools.product((0,1),repeat=n) if allrot else [(0,)*n]):
        rot=[h[::-1] if b else h for h,b in zip(H,bits)]
        for lam in itertools.product((1,-1),repeat=len(edges)):
            N+=1
            for k in modelB(edges,rot,lam): c[k]+=1
    return N,{k:str(F(c[k],N)) for k in ('bad','good','regular')}
K4=list(itertools.combinations(range(4),2)); H=halves(K4,4)
rec={}
for bits in itertools.product((0,1),repeat=4):
    rot=[h[::-1] if b else h for h,b in zip(H,bits)]
    for lam in itertools.product((1,-1),repeat=6):
        a=modelA(K4,rot,lam); b=modelB(K4,rot,lam); assert a==b
        rec[bits,lam]=a
print('models agree on',len(rec),'pairs')
def show(name,L):
    print(name,len(L),{k:str(F(sum(x.count(k) for x in L),len(L))) for k in('bad','good','regular')})
show('K4 uniform pairs',list(rec.values()))
# class = orbit under vertex flips (equivalence), then also Aut(K4)
idx={e:i for i,e in enumerate(K4)}
def cyc(bits,v):
    nb=[K4[e][1-a] for e,a in H[v]]; 
    return nb[::-1] if bits[v] else nb
def flip(p,v):
    b,l=p; b=tuple(x^(i==v) for i,x in enumerate(b)); l=tuple(-x if v in K4[i] else x for i,x in enumerate(l)); return b,l
def perm(p,s):
    b,l=p; L=[0]*6
    for i,(u,w) in enumerate(K4): L[idx[tuple(sorted((s[u],s[w])))]]=l[i]
    B=[0]*4
    for v in range(4):
        im=[s[x] for x in cyc(b,v)]; base=[K4[e][1-a] for e,a in H[s[v]]]
        B[s[v]]=0 if im in [base[i:]+base[:i] for i in range(3)] else 1
    return tuple(B),tuple(L)
def orbits(gens):
    seen=set(); reps=[]
    for p in rec:
        if p in seen: continue
        o={p};st=[p]
        while st:
            q=st.pop()
            for g in gens:
                r=g(q)
                if r not in o: o.add(r); st.append(r)
        assert len({tuple(rec[x].count(k) for k in('bad','good','regular')) for x in o})==1
        seen|=o; reps.append(o)
    return reps
fl=[lambda p,v=v:flip(p,v) for v in range(4)]
eq=orbits(fl); print('equivalence classes',len(eq),'sizes',{len(o) for o in eq})
show('K4 uniform equivalence classes',[rec[next(iter(o))] for o in eq])
iso=orbits(fl+[lambda p,s=s:perm(p,s) for s in((1,0,2,3),(1,2,3,0))])
show('K4 uniform isomorphism classes',[rec[next(iter(o))] for o in iso])
ori=[o for o in eq if any(all(x==1 for x in l) for b,l in o)]
show('K4 orientable only',[rec[next(iter(o))] for o in ori])
show('K4 nonorientable only',[rec[next(iter(o))] for o in eq if o not in ori])
print('theta',expect([(0,1)]*3,2,True))
def ring(k):
    E=[]
    for i in range(k):
        o=4*i; E+=[(o+a,o+b) for a,b in((0,1),(0,2),(1,2),(1,3),(2,3))]+[(o+3,(o+4)%(4*k))]
    return E
for k in (2,3):
    print('ring',k,expect(ring(k),4*k,False),'formula',k*(F(9,4)-F(9,16)*F(23,32)**(k-1)))
