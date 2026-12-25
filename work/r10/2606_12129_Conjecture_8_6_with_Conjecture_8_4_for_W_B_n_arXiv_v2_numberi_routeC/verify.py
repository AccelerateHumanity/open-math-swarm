"""Finite checks used in writeup.md.  Signed words x_1..x_n, values ordered as integers,
identity = (-n,...,-1); s_i swaps positions i,i+1 (up iff x_i<x_{i+1}); s_n negates position n (up iff x_n<0)."""
import itertools, sys
from pysat.solvers import Cadical153
def lenB(x):
    n=len(x)
    return sum(x[i]>x[j] for i in range(n) for j in range(i+1,n))+sum(x[i]+x[j]>0 for i in range(n) for j in range(i+1,n))+sum(v>0 for v in x)
def lenA(x):
    n=len(x); return sum(x[i]>x[j] for i in range(n) for j in range(i+1,n))
class G:
    def __init__(s,typ,n):
        s.typ,s.n=typ,n
        if typ=='A': s.id=tuple(range(1,n+1)); s.el=list(itertools.permutations(s.id)); s.len=lenA
        else:
            s.id=tuple(range(-n,0)); s.len=lenB
            s.el=[tuple(a*b for a,b in zip(p,e)) for p in itertools.permutations(range(1,n+1)) for e in itertools.product((1,-1),repeat=n)]
        s.L={x:s.len(x) for x in s.el}
        s.up={x:[] for x in s.el}; s.dn={x:[] for x in s.el}; s.weak=set()
        for x in s.el:
            for y,simple in s.refl(x):
                if s.L[y]==s.L[x]+1:
                    s.up[x].append(y); s.dn[y].append(x)
                    if simple: s.weak.add((x,y))
    def refl(s,x):
        n=s.n
        for i in range(n):
            for j in range(i+1,n):
                y=list(x); y[i],y[j]=y[j],y[i]; yield tuple(y), j==i+1
                if s.typ=='B':
                    y=list(x); y[i],y[j]=-y[j],-y[i]; yield tuple(y),False
            if s.typ=='B':
                y=list(x); y[i]=-y[i]; yield tuple(y), i==n-1
def solve(g):
    """all edge sets E, weak<=E<=Bruhat, satisfying the rhombus property"""
    var={}
    for x in g.el:
        for y in g.up[x]: var[(x,y)]=len(var)+1
    s=Cadical153()
    for e in g.weak: s.add_clause([var[e]])
    aux=[len(var)]
    for d,(nb,ed) in enumerate(((g.up,lambda a,b:(a,b)),(g.dn,lambda a,b:(b,a)))):
        for x in g.el:
            for a,b in itertools.combinations(nb[x],2):
                pre=[-var[ed(x,a)],-var[ed(x,b)]]
                zs=[]
                for q in set(nb[a])&set(nb[b]):
                    aux[0]+=1; z=aux[0]; p1,p2=var[ed(a,q)],var[ed(b,q)]
                    s.add_clause([-z,p1]); s.add_clause([-z,p2]); s.add_clause([z,-p1,-p2]); zs.append(z)
                s.add_clause(pre+zs)
                for z,w in itertools.combinations(zs,2): s.add_clause(pre+[-z,-w])
    out=[]; inv=[e for e in var if e not in g.weak]
    while s.solve():
        m=set(v for v in s.get_model() if v>0)
        E=set(g.weak)|{e for e in inv if var[e] in m}; out.append(E)
        s.add_clause([(-var[e] if var[e] in m else var[e]) for e in inv])
    return out
def is_distr(g,E):
    """transitive closure of E is a distributive lattice: check Phi(w)={join irreducibles <=w} is a bijection onto lower sets"""
    dn={x:[y for y in g.dn[x] if (y,x) in E] for x in g.el}
    below={}
    for x in sorted(g.el,key=g.L.get):
        s={x}
        for y in dn[x]: s|=below[y]
        below[x]=s
    ji=[x for x in g.el if len(dn[x])==1]
    phi={x:frozenset(p for p in ji if p in below[x]) for x in g.el}
    if len(set(phi.values()))!=len(g.el): return False
    # number of lower sets of ji
    low={frozenset()}; front=low
    while front:
        nf=set()
        for I in front:
            for p in ji:
                if p not in I and phi[p]-{p}<=I: nf.add(I|{p})
        low=low|nf; front=nf
        if len(low)>len(g.el): return False
    return low==set(phi.values()) and all((phi[x]<=phi[y])==(x in below[y]) for x in g.el for y in g.el)
def fval(E,w1,t,w2):
    a,b,c=sorted(t)
    H=(w1+(a,c,b)+w2,w1+(b,c,a)+w2) in E; Lo=(w1+(b,a,c)+w2,w1+(c,a,b)+w2) in E
    assert H!=Lo
    return 'H' if H else 'L'
def gval(E,w,a,b):
    """B2 coset data on last two positions, 0<a<b: the set of strict edges present"""
    m={}
    vals=[(e*x,f*y) for x,y in((a,b),(b,a)) for e in(1,-1) for f in (1,-1)]
    R={a:1,b:2,-a:-1,-b:-2}
    return frozenset(((R[p[0]],R[p[1]]),(R[q[0]],R[q[1]])) for p in vals for q in vals if lenB(q)==lenB(p)+1 and (w+p,w+q) in E)
def signed(T): return [tuple(sorted(e*t for e,t in zip(es,T))) for es in itertools.product((1,-1),repeat=len(T))]
def datum(E,n):
    """checks independence of position; returns (f,g)"""
    f={};gg={}
    els=[tuple(a*b for a,b in zip(p,e)) for p in itertools.permutations(range(1,n+1)) for e in itertools.product((1,-1),repeat=n)]
    for x in els:
        for i in range(n-2):
            t=x[i:i+3]
            if t[0]<t[1]<t[2]:
                v=fval(E,x[:i],t,x[i+3:]); assert f.setdefault(t,v)==v
        a,b=sorted(map(abs,x[-2:])); v=gval(E,x[:-2],a,b); assert gg.setdefault((a,b),v)==v
    return f,gg
def main():
    A2=solve(G('A',3)); print('S3',len(A2))
    gA=G('A',4); A3=[E for E in solve(gA)]; assert all(is_distr(gA,E) for E in A3); print('S4',len(A3))
    patA=set()
    for E in A3:
        f={}
        for t in itertools.combinations(range(1,5),3):
            d=(set(range(1,5))-set(t)).pop()
            v1=fval(E,(d,),t,()); v2=fval(E,(),t,(d,)); assert v1==v2; f[t]=v1
        patA.add(tuple(f[t] for t in itertools.combinations(range(1,5),3)))
    print('T1 ok; S4 patterns on 123,124,134,234:',sorted(patA)); assert len(patA)==5
    gB2=G('B',2); B2=solve(gB2); print('B2',len(B2))
    gB=G('B',3); B3=solve(gB); assert all(is_distr(gB,E) for E in B3); print('B3',len(B3))
    dat=[datum(E,3) for E in B3]
    names={}
    for E in B2: names[gval(E,(),1,2)]=None
    for i,k in enumerate(sorted(names,key=lambda s:sorted(s-frozenset()))): names[k]=i
    for k,i in names.items(): print('g',i,sorted((p,q) for p,q in k if (p,q) not in gB2.weak))
    for f,gg in dat: print({k:v for k,v in f.items()},{k:names[v] for k,v in gg.items()})
    # (C) all data on [4]
    T3=list(itertools.combinations(range(1,5),3)); sol=[]
    def rel(T,d):
        R={i+1:T[i] for i in range(3)}; R.update({-i:-v for i,v in list(R.items())})
        return {tuple(R[z] for z in k):v for k,v in d[0].items()},{tuple(R[z] for z in k):names[v] for k,v in d[1].items()}
    for ch in itertools.product(range(len(dat)),repeat=4):
        f={};gg={};ok=True
        for T,c in zip(T3,ch):
            ff,g2=rel(T,dat[c])
            f.update(ff)
            for k,v in g2.items():
                if gg.setdefault(k,v)!=v: ok=False
            if not ok: break
        if ok and all(tuple(f[t] for t in itertools.combinations(q,3)) in patA for q in signed((1,2,3,4))): sol.append((ch,f,gg))
    print('(C) number of [4]-data:',len(sol))
    for s in sol: print(s[0],s[2])
    return dat,sol
if __name__=='__main__': main()
