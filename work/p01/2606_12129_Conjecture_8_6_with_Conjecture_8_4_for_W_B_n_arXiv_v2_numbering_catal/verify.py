"""Finite checks for the B_n middle-order classification.
Signed permutations are tuples (positions 1..n); s_0 negates position 1,
s_i swaps positions i,i+1.  (Paper's s_i is our s_{n-i}.)
A 'rhombus set' = set E of Bruhat covers containing all right weak covers such that two
upper (lower) E-covers of one element have exactly one common upper (lower) E-cover."""
import sys
from itertools import permutations, product, combinations
from pysat.solvers import Cadical153, Glucose4

def length(w, typ):
    n=len(w)
    l=sum(w[i]>w[j] for i in range(n) for j in range(i+1,n))
    if typ=='B': l+=sum(w[i]+w[j]<0 for i in range(n) for j in range(i,n))
    return l
def refl(n,typ):
    R=[('t',p,q) for p in range(n) for q in range(p+1,n)]
    if typ=='B': R+=[('m',p,q) for p in range(n) for q in range(p+1,n)]+[('f',p,p) for p in range(n)]
    return R
def act(w,r):
    w=list(w);k,p,q=r
    if k=='t': w[p],w[q]=w[q],w[p]
    elif k=='m': w[p],w[q]=-w[q],-w[p]
    else: w[p]=-w[p]
    return tuple(w)
def simple(r): return (r[0]=='t' and r[2]==r[1]+1) or (r[0]=='f' and r[1]==0)
def elements(n,typ):
    for p in permutations(range(1,n+1)):
        if typ=='A': yield p
        else:
            for s in product((1,-1),repeat=n): yield tuple(a*b for a,b in zip(p,s))
class G:
    def __init__(g,n,typ):
        g.n,g.typ=n,typ; g.W=list(elements(n,typ)); g.L={w:length(w,typ) for w in g.W}
        R=refl(n,typ); g.up={w:{} for w in g.W}; g.dn={w:{} for w in g.W}
        for w in g.W:
            for r in R:
                v=act(w,r)
                if g.L[v]==g.L[w]+1: g.up[w][v]=r; g.dn[v][w]=r
        g.var={}
        for w in g.W:
            for v,r in g.up[w].items():
                if not simple(r): g.var[(w,v)]=len(g.var)+1
    def clauses(g):
        for nb,o in ((g.up,lambda a,b:(a,b)),(g.dn,lambda a,b:(b,a))):
            for u in g.W:
                for a,b in combinations(nb[u],2):
                    base=[-g.var[o(u,x)] for x in (a,b) if o(u,x) in g.var]
                    gr=[[g.var[o(x,q)] for x in (a,b) if o(x,q) in g.var] for q in nb[a] if q in nb[b]]
                    for ch in product(*gr): yield base+list(ch)
                    for g1,g2 in combinations(gr,2): yield base+[-x for x in g1+g2]
    def solve(g):
        s=Cadical153(); [s.add_clause(c) for c in g.clauses()]
        inv={i:e for e,i in g.var.items()}; out=[]
        while s.solve():
            m=s.get_model(); out.append(frozenset(inv[x] for x in m if x>0 and x in inv))
            s.add_clause([-x for x in m if abs(x) in inv] or [])
            if not g.var: break
        return out
def std(w):
    a=sorted(abs(x) for x in w); return tuple((1 if x>0 else -1)*(a.index(abs(x))+1) for x in w)
def stdA(w):
    a=sorted(w); return tuple(a.index(x)+1 for x in w)
def restrict(E,pos,fix,st):
    """edges inside the coset: entries outside window `pos` equal to fix; standardised"""
    n=max(len(e[0]) for e in E) if E else 0
    out=set()
    for u,v in E:
        if all(u[i]==v[i]==c for i,c in fix.items()): out.add((st([u[i] for i in pos]),st([v[i] for i in pos])))
    return frozenset(out)
# combinatorial data D(n): recursive (K, data on [K], tree on top block, bit)
def trees(vals):
    if len(vals)==1: return [vals[0]]
    return [(l,r) for i in range(1,len(vals)) for l in trees(vals[:i]) for r in trees(vals[i:])]
def data(n):
    """list of blocks (bottom first): (values, tree-or-'x1'/'x2', bit)"""
    if n==0: return [()]
    out=[]
    for K in range(n):
        top=tuple(range(K+1,n+1))
        for low in data(K):
            for t in trees(top):
                for b in ((0,1) if K>=1 and n-K>=2 else (None,)): out.append(low+((top,t,b),))
        if K==0 and n==2: out+=[(((1,2),'x1',None),),(((1,2),'x2',None),)]
    return out
def rtree(t,V):
    if isinstance(t,int): return V.index(t)+1 if t in V else None
    a,b=rtree(t[0],V),rtree(t[1],V)
    return b if a is None else a if b is None else (a,b)
def rdata(D,V):
    out=[]
    for vals,t,b in D:
        v=[x for x in vals if x in V]
        if not v: continue
        top=tuple(V.index(x)+1 for x in v)
        if isinstance(t,str): tt=t if len(v)==2 else 1 if v[0]==V[0] and len(v)==1 else None; tt=top[0] if len(v)==1 else t
        else: tt=rtree(t,V)
        out.append((top,tt,b if out and len(v)>=2 else None))
    return tuple(out)
if __name__=='__main__':
    g={('A',3):G(3,'A'),('A',4):G(4,'A'),('B',2):G(2,'B'),('B',3):G(3,'B'),('B',4):G(4,'B')}
    S={k:x.solve() for k,x in g.items()}
    print('rhombus sets',{k:len(v) for k,v in S.items()},'data',[len(data(n)) for n in range(1,9)])
    # A4 -> A3 patterns
    fam=set()
    for E in S['A',4]:
        f=[]
        for d in range(1,5):
            a=restrict(E,(1,2,3),{0:d},stdA); b=restrict(E,(0,1,2),{3:d},stdA); assert a==b
            assert a in S['A',3]; f.append(a)
        fam.add(tuple(f))
    assert len(fam)==len(S['A',4]); print('C1 S4: shift invariance, S3-patterns determine: ok')
    # B4 -> B3
    fam=[]
    for E in S['B',4]:
        f=[]
        for c in range(1,5):
            a=restrict(E,(0,1,2),{3:c},std); b=restrict(E,(0,1,2),{3:-c},std); assert a==b and a in S['B',3]; f.append(a)
        fam.append(tuple(f))
    assert len(set(fam))==len(S['B',4])==25; print('C2 B4: context-free, B3-patterns determine: ok')
    # labelling B3 orders <-> data(3) matching families
    D3=data(3); D4=data(4)
    want=[tuple(D3.index(rdata(D,[x for x in range(1,5) if x!=c])) for c in range(1,5)) for D in D4]
    assert len(set(want))==25
    idx=[tuple(S['B',3].index(p) for p in f) for f in fam]
    good=[p for p in permutations(range(8)) if {tuple(p[i] for i in f) for f in idx}==set(want)]
    assert good; print('C3 labellings B3 orders <-> data(3) with families = data(4)-families:',len(good))
    # gluing test for n=5,6 (brute force extension)
    W4=set(want); from collections import defaultdict
    for n in (5,6):
        T=list(combinations(range(1,n+1),3)); Q=list(combinations(range(1,n+1),4)); sols=[{}]
        for q in Q:
            tr=[tuple(x for x in q if x!=c) for c in q]; new=[]
            for s in sols:
                for w in W4:
                    if all(s.get(t,x)==x for t,x in zip(tr,w)): z=dict(s); z.update(zip(tr,w)); new.append(z)
            sols=new
        print('C4 glued families n=%d:'%n,len(sols),'data',len(data(n)))
