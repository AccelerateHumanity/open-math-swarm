"""Literal transcription of the Lean definitions (Triangulation, VertexStep, FaceStep,
IsPseudomanifold), tested on the paper's own examples. f-vectors to compare with:
D_0 = (6,13,18,15,6), D_k has f4=6+4k, f0=6+3k; all are pseudomanifolds."""
from itertools import combinations, permutations
class T:
    def __init__(s): s.n=0; s.glue={}; s.map={}
    def new(s,k): s.n+=k; return s.n-k
    def join(s,a,i,b,p):
        x=(a,i); y=(b,p[i]); assert x!=y and x not in s.glue and y not in s.glue
        inv=[0]*5
        for u in range(5): inv[p[u]]=u
        s.glue[x]=y; s.glue[y]=x; s.map[x]=tuple(p); s.map[y]=tuple(inv)
    def check(s):  # the axioms of the Lean structure
        X=[(a,i) for a in range(s.n) for i in range(5)]
        for x in X:
            g=s.glue[x]; assert s.glue[g]==x and g!=x and s.map[x][x[1]]==g[1]
            assert all(s.map[g][s.map[x][u]]==u for u in range(5))
        seen={0}; st=[0]
        while st:
            a=st.pop()
            for i in range(5):
                b=s.glue[a,i][0]
                if b not in seen: seen.add(b); st.append(b)
        assert len(seen)==s.n
    def orbits(s,k):  # classes of ordered faces (injective lists of k corners) under FaceStep
        cls={}
        for a in range(s.n):
            for t in permutations(range(5),k):
                if (a,t) in cls: continue
                c=len(cls); cls[a,t]=c; st=[(a,t)]
                while st:
                    b,u=st.pop()
                    for i in range(5):
                        if i in u: continue
                        y=(s.glue[b,i][0],tuple(s.map[b,i][v] for v in u))
                        if y not in cls: cls[y]=c; st.append(y)
        return cls
    def fvec(s):
        out=[];pm=True
        for k in range(1,6):
            cls=s.orbits(k); par={}
            def f(x):
                while par.setdefault(x,x)!=x: x=par[x]
                return x
            for a in range(s.n):
                for t in combinations(range(5),k):
                    L=[cls[a,q] for q in permutations(t)]
                    if len(set(L))<len(L): pm=False
                    for z in L: par[f(z)]=f(L[0])
            out.append(len({f(c) for c in cls.values()}))
        return tuple(out),pm
def tr(i,j):
    p=list(range(5)); p[i],p[j]=p[j],p[i]; return p
def close(t):
    for j in range(t.n):
        if (j,3) not in t.glue:
            for i in range(2): t.join(j,i,j,tr(i,3-i))
def dumpling(k):
    t=T(); t.new(6)
    for i in range(5): t.join(0,i,5-i,tr(i,4))
    layer=list(range(1,6))
    for r in range(k):
        b=t.new(4); p=layer.pop(0)
        for i in range(4): t.join(p,i,b+3-i,tr(i,4)); 
        layer+=range(b,b+4)
    close(t); return t
def double():
    t=T(); t.new(2)
    for i in range(5): t.join(0,i,1,list(range(5)))
    return t
def rev():  # non-pseudomanifold test: double of a simplex with one gluing changed by a transposition
    t=T(); t.new(2)
    for i in range(4): t.join(0,i,1,list(range(5)))
    t.join(0,4,1,[1,0,2,3,4]); return t
for name,t in [("double",double()),("double, one gluing twisted by a transposition",rev())]+[(f"D_{k}",dumpling(k)) for k in range(6)]:
    t.check(); print(name,*t.fvec())
