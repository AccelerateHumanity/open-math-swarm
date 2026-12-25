"""Middle orders on B_n and quotients as SAT models.
Signed permutations = tuples; letters ordered 1<2<..<n<-n<..<-1; s_i swaps positions i,i+1 (i<n), s_n negates the last position.
Identity = (1,..,n). Variables: Bruhat covers. Local axioms (equivalent to 'distributive lattice', see writeup)."""
import itertools,sys
from pysat.solvers import Cadical153
def key(n,a): return a if a>0 else 2*n+1+a
def length(n,v):
    k=[key(n,a) for a in v]; N=2*n+1; L=0
    for i in range(n):
        if k[i]>n: L+=1
        for j in range(i+1,n):
            L+= k[i]>k[j]
            L+= k[i]>N-k[j]
    return L
def nbrs(n,v):
    for i in range(n):
        yield v[:i]+(-v[i],)+v[i+1:]
        for j in range(i+1,n):
            a,b=v[i],v[j]
            yield v[:i]+(b,)+v[i+1:j]+(a,)+v[j+1:]
            yield v[:i]+(-b,)+v[i+1:j]+(-a,)+v[j+1:]
def is_weak(n,v,w):
    d=[i for i in range(n) if v[i]!=w[i]]
    if len(d)==1: return d[0]==n-1
    return d[1]==d[0]+1 and v[d[0]]==w[d[1]]
class Model:
    def __init__(s,n,elts=None):
        s.n=n
        if elts is None:
            elts=[tuple(a*b for a,b in zip(p,e)) for p in itertools.permutations(range(1,n+1)) for e in itertools.product((1,-1),repeat=n)]
        s.elts=elts; S=set(elts); s.len={v:length(n,v) for v in elts}
        s.up={v:[w for w in nbrs(n,v) if w in S and s.len[w]==s.len[v]+1] for v in elts}
        s.dn={v:[] for v in elts}
        s.var={}
        for v in elts:
            for w in s.up[v]: s.dn[w].append(v); s.var[v,w]=len(s.var)+1
        s.cl=[]; s.nv=len(s.var)
        for (v,w),x in s.var.items():
            if is_weak(n,v,w): s.cl.append([x])
        for up,e in ((s.up,lambda a,b:s.var[a,b]),(s.dn,lambda a,b:s.var[b,a])):
            for u in elts:
                U=up[u]
                mids={}
                for i in range(len(U)):
                    for j in range(i):
                        a,b=U[i],U[j]; gs=[]
                        for c in set(up[a])&set(up[b]):
                            s.nv+=1; g=s.nv; gs.append(g)
                            s.cl+=[[-g,e(a,c)],[-g,e(b,c)],[g,-e(a,c),-e(b,c)]]
                        s.cl.append([-e(u,a),-e(u,b)]+gs)
                        for g,h in itertools.combinations(gs,2): s.cl.append([-e(u,a),-e(u,b),-g,-h])
                if up is s.up:
                    for a in U:
                        for c in up[a]: mids.setdefault(c,[]).append(a)
                    for c,M in mids.items():
                        for t in itertools.combinations(M,3): s.cl.append([-e(u,a) for a in t]+[-e(a,c) for a in t])
    def enum(s,limit=10**6,extra=()):
        S=Cadical153(bootstrap_with=s.cl+list(extra)); out=[]
        while len(out)<limit and S.solve():
            m=set(x for x in S.get_model() if x>0); sol=frozenset(k for k,x in s.var.items() if x in m)
            out.append(sol); bl=[-x if x in m else x for k,x in s.var.items() if not is_weak(s.n,*k)]
            if not bl: break
            S.add_clause(bl)
        return out
def quotient(n,k):
    """minimal representatives of W_J\\W, J=S-{s_k}"""
    out=[]
    for pos in itertools.combinations(range(n),k):
        for e in itertools.product((1,-1),repeat=k):
            v=[0]*n; E=dict(zip(pos,e)); lab=1
            for p in range(n):
                if p in E and E[p]>0: v[p]=lab; lab+=1
            for p in reversed(range(n)):
                if p in E and E[p]<0: v[p]=-lab; lab+=1
            b=k+1
            for p in range(n):
                if p not in E: v[p]=b; b+=1
            out.append(tuple(v))
    return out
