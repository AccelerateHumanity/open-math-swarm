"""Independent recheck (review, PROOF part). Exact rationals; graph built as Mycielskian of C5."""
from fractions import Fraction as F
import itertools, random, math, sys
import networkx as nx
V=['w']+[f'u{i}' for i in range(5)]+[f'v{i}' for i in range(5)]
E=set()
for i in range(5):
    E|={frozenset((f'v{i}',f'v{(i+1)%5}')),frozenset((f'u{i}',f'v{(i-1)%5}')),frozenset((f'u{i}',f'v{(i+1)%5}')),frozenset((f'u{i}','w'))}
G=nx.Graph([tuple(e) for e in E])
assert len(G)==11 and len(E)==20
assert nx.is_isomorphic(G,nx.mycielski_graph(4)), "not Groetzsch"
print('11 vertices, 20 edges, isomorphic to mycielski_graph(4); triangles:',sum(nx.triangles(G).values()))
p0=dict(w=-1,u0=-3,u1=1,u2=-3,u3=5,u4=0,v0=-5,v1=3,v2=-5,v3=3,v4=0)
a=dict(u0=0,u1=-1,u3=4,v0=3,v1=-1,v2=-3,v4=1)
Fx=['w','u2','u4','v3']
c={}
for x in a:
    n=[y for y in G[x] if y in Fx]; assert len(n)==1; c[x]=n[0]
print('anchor',c)
order=[('v0','v1'),('u0','v4'),('u0','v1'),('v1','v2'),('u1','v0'),('u1','v2'),('u3','v2'),('u3','v4'),('v4','v0')]
assert {frozenset(e) for e in order}=={e for e in E if all(x in a for x in e)}
assert len({e for e in E if all(x in Fx for x in e)})==4
l={e:F(1,10) for e in order}; l[('u3','v2')]=F(2)
def data(p):
    h={x:(p[x]-p[c[x]])**2-(a[x]-p[c[x]])**2 for x in a}
    g={(x,y):(h[x]+h[y]-(p[x]-p[y])**2+(a[x]-a[y])**2)/F(2) for x,y in order}
    r={x:h[x]-sum(l[e]**2 for e in order if e[0]==x)-sum((g[e]/l[e])**2 for e in order if e[1]==x) for x in a}
    return h,g,r
h,g,r=data({k:F(v) for k,v in p0.items()})
print('h',{k:str(v) for k,v in h.items()});print('g',{k:str(v) for k,v in g.items()});print('r',{k:str(v) for k,v in r.items()})
assert min(r.values())>0
def build(p):
    h,g,r=data(p); assert min(r.values())>0
    q={y:[float(p[y])]+[0.]*16 for y in Fx}
    for j,x in enumerate(a):
        z=[0.]*16
        for i,e in enumerate(order):
            if e[0]==x:z[i]=float(l[e])
            if e[1]==x:z[i]=float(g[e]/l[e])
        z[9+j]=math.sqrt(r[x]); q[x]=[float(a[x])]+z
    return q
def d2(s,t): return sum((i-j)**2 for i,j in zip(s,t))
def test(p):
    q=build(p)
    err=max(abs(d2(q[x],q[y])-float(p[x]-p[y])**2) for x,y in map(tuple,E))
    return err,d2(q['u0'],q['v3']),float(p['u0']-p['v3'])**2
print('at p0: max edge error, d2q(u0,v3), d2p',test({k:F(v) for k,v in p0.items()}))
# rigorous sup-norm radius by interval arithmetic
class I:
    def __init__(s,a,b):s.a=a;s.b=b
def iv(o):return o if isinstance(o,I) else I(F(o),F(o))
def add(x,y):return I(x.a+y.a,x.b+y.b)
def neg(x):return I(-x.b,-x.a)
def sq(x):
    hi=max(x.a**2,x.b**2);return I(F(0) if x.a<=0<=x.b else min(x.a**2,x.b**2),hi)
def sc(x,k):return I(x.a*k,x.b*k)
def ok(eps):
    # expand linear forms: h_x=(p_x-a_x)(p_x+a_x-2p_c) ; g computed as interval sum of simplified terms
    d=lambda x:I(p0[x]-eps,p0[x]+eps)
    def mul(x,y):
        t=[x.a*y.a,x.a*y.b,x.b*y.a,x.b*y.b];return I(min(t),max(t))
    H={x:mul(add(d(x),iv(-a[x])),add(add(d(x),iv(a[x])),sc(neg(d(c[x])),1) if 0 else I(-2*d(c[x]).b,-2*d(c[x]).a))) for x in a}
    # 2g = 2 p_x p_y -2 a_x a_y -2 p_c(x)(p_x-a_x) -2 p_c(y)(p_y-a_y)
    gg={}
    for x,y in order:
        t=add(mul(d(x),d(y)),iv(-a[x]*a[y]))
        for s in (x,y): t=add(t,neg(mul(d(c[s]),add(d(s),iv(-a[s])))))
        gg[x,y]=t
    for x in a:
        lo=H[x].a-sum(l[e]**2 for e in order if e[0]==x)-sum(sq(gg[e]).b/l[e]**2 for e in order if e[1]==x)
        if lo<=0:return False
    # d2q-d2p = (p_v3)^2+h - (pu0-pv3)^2
    q=add(sq(d('v3')),H['u0']); return q.b<sq(add(d('u0'),neg(d('v3')))).a
eps=max(F(k,1000) for k in range(1,200) if ok(F(k,1000)))
print('all conditions proved for |p-p0|_inf <=',eps)
random.seed(1);m=0;dmin=99
for _ in range(300):
    p={k:F(v)+eps*F(random.randint(-10**9,10**9),10**9) for k,v in p0.items()}
    e,x,y=test(p);m=max(m,e);dmin=min(dmin,y-x)
print('300 random p in that box: max edge error',m,'min d2p-d2q',dmin)
