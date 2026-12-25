# Independent exact recheck (own code): set-valued DP on (visited set, position), no use of the author's scripts.
from fractions import Fraction as F
import random
from itertools import combinations
def chain(n,c,lazy=False):
    w=[sum(c[x][y] for y in range(n)) for x in range(n)]; T=sum(w)
    P=[[F(c[x][y],w[x]) for y in range(n)] for x in range(n)]
    if lazy: P=[[P[x][y]/2+(F(1,2) if x==y else 0) for y in range(n)] for x in range(n)]
    return P,[F(a,T) for a in w]
def law(P,pi,t):
    n=len(pi); d={(1<<x,x):pi[x] for x in range(n)}
    for _ in range(t):
        e={}
        for (S,x),p in d.items():
            for y in range(n):
                if P[x][y]: k=(S|1<<y,y); e[k]=e.get(k,0)+p*P[x][y]
        d=e
    r={}
    for (S,x),p in d.items(): r[S]=r.get(S,0)+p
    return r
def union(P,pi,ts):
    r={0:F(1)}
    for t in ts:
        l=law(P,pi,t); s={}
        for A,p in r.items():
            for B,q in l.items(): s[A|B]=s.get(A|B,0)+p*q
        r=s
    return r
def tail(r,y): return sum(p for S,p in r.items() if bin(S).count('1')>=y)
def net(n,E):
    c=[[0]*n for _ in range(n)]
    for a,b,w in E: c[a][b]=c[b][a]=w
    return c
P,pi=chain(4,net(4,[(0,1,1),(1,2,1),(2,3,7),(3,0,7),(3,3,2034)]),True)
A=[[2048,256,0,1792],[1024,2048,1024,0],[0,256,2048,1792],[7,0,7,4082]]
assert all(P[x][y]==F(A[x][y],4096) for x in range(4) for y in range(4))
assert pi==[F(b,2066) for b in (8,2,8,2048)]
u,o=union(P,pi,(2,2)),law(P,pi,4)
for y in range(1,5): print('y',y,'two',tail(u,y),float(tail(u,y)),'one',tail(o,y),float(tail(o,y)))
assert tail(u,4)==F(72879181,279730978816) and tail(o,4)==F(41151593,138646913024)
print('N1',tail(o,4)*2066*4096**4,'N2',tail(u,4)*2066**2*4096**4)
print('E two',float(sum(p*bin(S).count('1') for S,p in u.items())),'E one',float(sum(p*bin(S).count('1') for S,p in o.items())))
l2=law(P,pi,2)
for i in range(1,5):
  print('single 2-step walk, size',i,float(sum(p for S,p in l2.items() if bin(S).count('1')==i)))
c4=net(4,[(0,1,1),(1,2,1),(2,3,1),(3,0,1),(3,3,100)])
print('4-cycle loop100 (1,1,1)',[tail(f,4) for f in (union(*chain(4,c4),(1,1,1)),law(*chain(4,c4),3))])
c5=net(5,[(0,1,1),(1,2,1),(2,3,1),(3,4,1),(4,0,1),(4,4,50)])
print('5-cycle loop50 (2,2)',[tail(f,5) for f in (union(*chain(5,c5),(2,2)),law(*chain(5,c5),4))])
# Theorem 1 family, every partition of t (3..6) with >=2 parts, at the W promised by the write-up
def parts(t,m=None):
    m=m or t
    if t==0: yield (); return
    for a in range(min(t,m),0,-1):
        for r in parts(t-a,a): yield (a,)+r
for t in range(3,7):
  for ts in parts(t):
    k=len(ts)
    if k<2: continue
    W=2**(t-2)*(k*(k-1)//2)*((t+1)*(2*t+4))**2
    E=[(i,i+1,1) for i in range(t-1)]+[(0,t,3),(t-1,t,3),(t,t,W)]
    for lz in (False,True):
      Q,q=chain(t+1,net(t+1,E),lz)
      a,b=tail(union(Q,q,ts),t+1),tail(law(Q,q,t),t+1)
      if not lz: assert a<b and b*(W+2*t+10)*2**(t-2)>=3,(ts,)
      elif not a<b: print('lazy: no failure at this W for',ts)
print('Theorem 1 family ok')
# (1,1) positive case
rng=random.Random(5); mn=None
for _ in range(3000):
    n=rng.randint(2,5); s=rng.choice([1,3,50,1000])
    c=[[0]*n for _ in range(n)]
    for x in range(n):
        for y in range(x,n):
            if rng.random()<.75: c[x][y]=c[y][x]=rng.randint(1,s)
    if any(sum(r)==0 for r in c): continue
    P,pi=chain(n,c); a,b=union(P,pi,(1,1)),law(P,pi,2)
    for y in (2,3): assert tail(a,y)>=tail(b,y)
    m=lambda x,y:pi[x]*P[x][y]
    O=sum(pi[x]-m(x,x) for x in range(n))
    D=sum(m(x,x)*(pi[x]-m(x,x))*(1/pi[x]-3)+m(x,x)*(O-pi[x]+m(x,x)) for x in range(n))+sum(m(x,y)**2*(1/pi[x]-2) for x in range(n) for y in range(n) if x!=y)
    assert D==tail(a,3)-tail(b,3)
print('(1,1) identity and sign ok')
