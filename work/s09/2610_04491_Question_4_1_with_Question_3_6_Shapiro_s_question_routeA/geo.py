"""SAT search: graph with vertex set H x {0..k-1}, H a group acting freely by left mult,
geodetic up to distance D.  Edge variable e(i,j,h): (g,i) ~ (g h, j) for every g."""
import itertools,sys,time
from pysat.solvers import Cadical153
class Z:
    one=0
    def mul(s,a,b): return a+b
    def inv(s,a): return -a
class Amalgam:
    """A *_C B given by finite groups as permutation tuples is overkill: elements = tuple of coset syllables + c.
    Here: finite groups by mult tables, C={0,sA} ~ {0,sB}."""
    def __init__(s,A,sA,B,sB):
        # A,B : multiplication tables with identity 0
        s.T=(A,B); s.s=(sA,sB); s.one=((),0)
        s.rep=[]; s.dec=[]
        for T,z in ((A,sA),(B,sB)):
            n=len(T); dec={}
            for x in range(n):
                if x in dec: continue
                y=T[x][z]
                dec[x]=(x,0); dec[y]=(x,1)
            s.dec.append(dec)
        s.cache={}
    def rmulf(s,g,f,x):
        """g * x, x in factor f"""
        syl,c=g; T=s.T[f]; z=s.s[f]
        if c: x=T[z][x]
        if syl and syl[-1][0]==f:
            x=T[syl[-1][1]][x]; syl=syl[:-1]
        u,c=s.dec[f][x]
        if u: syl=syl+((f,u),)
        return (syl,c)
    def mul(s,a,b):
        k=(a,b); r=s.cache.get(k)
        if r is not None: return r
        g=a
        for f,u in b[0]: g=s.rmulf(g,f,u)
        if b[1]: g=s.rmulf(g,0,s.s[0])
        s.cache[k]=g
        return g
    def inv(s,a):
        g=s.one
        if a[1]: g=s.rmulf(g,0,s.s[0])
        for f,u in reversed(a[0]):
            T=s.T[f]; v=T[u].index(0); g=s.rmulf(g,f,v)
        return g
    def ball(s,n):
        S={s.one}; fr=[s.one]
        out=set()
        for f in (0,1):
            for x in range(len(s.T[f])): out.add(s.rmulf(s.one,f,x))
        S|=out
        while True:
            N={s.rmulf(g,f,x) for g in S for f in (0,1) for x in range(len(s.T[f]))}
            N={g for g in N if len(g[0])<=n}|S
            if N==S: break
            S=N
        return sorted(S,key=lambda g:(len(g[0]),g))
def cyc(n): return [[(i+j)%n for j in range(n)] for i in range(n)]
def dih(n): # element (i,e): i+n*e ; r^i s^e
    def m(a,b):
        i,e=a%n,a//n; j,f=b%n,b//n
        return ((i+(-j if e else j))%n)+n*((e+f)%2)
    return [[m(a,b) for b in range(2*n)] for a in range(2*n)]
def C4D3(): return Amalgam(cyc(4),2,dih(3),3)
def D3D3(): return Amalgam(dih(3),3,dih(3),3)
class Search:
    def __init__(s,G,k,V,D,maxw=None,verbose=False):
        """V: list of voltages (closed under inverse)"""
        s.G=G;s.k=k;s.D=D;s.n=0;s.S=Cadical153();s.e={};s.V=V;s.ncl=0
        for h in V:
            hi=G.inv(h)
            for i in range(k):
                for j in range(k):
                    if h==G.one and i==j: continue
                    if (i,j,h) not in s.e: s.e[(i,j,h)]=s.e[(j,i,hi)]=s.new()
        s.vars=sorted(set(s.e.values())); s.key={}
        for a,v in s.e.items(): s.key.setdefault(v,a)
        s.nb=[[(j,h,s.e[(i,j,h)]) for h in V for j in range(k) if (i,j,h) in s.e] for i in range(k)]
        s.R=[]
        for i in range(k): s.build(i,maxw)
    def new(s): s.n+=1; return s.n
    def cl(s,c): s.S.add_clause(c); s.ncl+=1
    def build(s,i,maxw):
        G=s.G
        cur={(G.one,i):True}      # R_0
        levels=[cur]
        for m in range(s.D):
            P={}
            for (g,a),lit in cur.items():
                for j,h,ev in s.nb[a]:
                    w=(G.mul(g,h),j)
                    if w==(G.one,i): continue
                    if maxw and not maxw(w[0]): continue
                    if lit is True: p=ev
                    else:
                        p=s.new(); s.cl([-p,lit]); s.cl([-p,ev]); s.cl([p,-lit,-ev])
                    P.setdefault(w,[]).append(p)
            nxt={(G.one,i):True}
            for w,ps in P.items():
                old=cur.get(w)
                assert old is not True
                o=[old] if old else []
                if len(ps)+len(o)==1: r=(ps+o)[0]
                else:
                    r=s.new(); s.cl([-r]+ps+o)
                    for p in ps+o: s.cl([-p,r])
                nxt[w]=r
                # uniqueness: unless old, at most one p
                if len(ps)>1:
                    if len(ps)<=5:
                        for a,b in itertools.combinations(ps,2): s.cl([-a,-b]+o)
                    else:
                        q=None
                        for t,p in enumerate(ps):
                            if q is None: q=s.new(); s.cl([-p,q]); continue
                            s.cl([-p,-q]+o)
                            if t<len(ps)-1:
                                q2=s.new(); s.cl([-q,q2]); s.cl([-p,q2]); q=q2
            cur=nxt; levels.append(cur)
        s.R.append(levels)
    def model(s):
        m=set(x for x in s.S.get_model() if x>0)
        return [s.key[v] for v in s.vars if v in m]
def adjacency(G,k,E):
    nb=[set() for _ in range(k)]
    for i,j,h in E: nb[i].add((j,h)); nb[j].add((i,G.inv(h)))
    return [sorted(x) for x in nb]
def check(G,k,E,depth):
    """first distance at which a pair has >1 geodesic, or None"""
    nb=adjacency(G,k,E); best=None
    for i in range(k):
        dist={(G.one,i):0}; fr=[(G.one,i)]
        for d in range(1,depth+1):
            cnt={}
            for g,a in fr:
                for j,h in nb[a]:
                    w=(G.mul(g,h),j)
                    if w not in dist: cnt[w]=cnt.get(w,0)+1
            if any(c>1 for c in cnt.values()):
                if best is None or d<best: best=d
                break
            for w in cnt: dist[w]=d
            fr=list(cnt)
            if best and d>=best: break
    return best
