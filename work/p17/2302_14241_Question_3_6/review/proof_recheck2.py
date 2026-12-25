# Own recheck of the write-up's numerical claims for Theorems 2, 3 and lazy (s,1).
import sys,io,contextlib
from fractions import Fraction as F
from math import comb,exp,factorial
src=open(__file__.replace('recheck2','recheck')).read().split("P,pi=chain(4,net(4")[0]; exec(src)
# Theorem 2, t=(5,5), m=100: state (set of L+h visited, number a of leaves visited, position)
def star(m,T,s):
    adj={('v',i):[] for i in range(1,T+1)}
    def e(a,b): adj.setdefault(a,[]).append(b); adj.setdefault(b,[]).append(a)
    for i in range(1,T): e(('v',i),('v',i+1))
    e(('v',T),'h'); e('w',('v',1)); e('w',('v',2))
    core=list(adj); tot=2*(m+T+2); dg={c:len(adj[c])+(m if c=='h' else 0) for c in core}
    assert sum(dg.values())+m==tot
    d={(frozenset([c]),0,c):F(dg[c],tot) for c in core}; d[(frozenset(),1,'leaf')]=F(m,tot)
    for _ in range(s):
        n={}
        def add(k,p): n[k]=n.get(k,0)+p
        for (S,a,x),p in d.items():
            if x=='leaf': add((S|{'h'},a,'h'),p); continue
            for y in adj[x]: add((S|{y},a,y),p/dg[x])
            if x=='h':
                if a: add((S,a,'leaf'),p*F(a,m+1))
                add((S,a+1,'leaf'),p*F(m-a,m+1))
        d=n
    r={}
    for (S,a,x),p in d.items(): r[S,a]=r.get((S,a),0)+p
    return r
m=100; one=sum(p for (S,a),p in star(m,10,10).items() if len(S)+a>=11)
l=star(m,10,5); two=0
for (S,a),p in l.items():
    for (U,b),q in l.items():
        c=len(S|U)
        for o in range(min(a,b)+1):   # overlap of leaf sets is hypergeometric by symmetry
            if c+a+b-o>=11: two+=p*q*F(comb(a,o)*comb(m-a,b-o),comb(m,b))
print('Thm2 m=100 (5,5): two',float(two),'one',float(one)); assert two<one
# Theorem 3, t=(1,1), n=5, W=1e6
def cont(n,W,s):
    E=[(j-1,j,n**(j-1)) for j in range(1,n+1)]+[(n,n,W)]
    P,pi=chain(n+1,net(n+1,E)); P=[[float(v) for v in r] for r in P]; pi=[float(v) for v in pi]
    r={}
    for q in range(30):
        for S,p in law(P,pi,q).items(): r[S]=r.get(S,0)+p*exp(-s)*s**q/factorial(q)
    return r
a=cont(5,10**6,1.); b=cont(5,10**6,2.)
print('Thm3: two',sum(p*q for S,p in a.items() for U,q in a.items() if S|U==63),'one',b[63])
# lazy (s,1): search a weight pattern on a cycle with a loop
for n in (4,5,6):
  for ts in ((2,1),(3,1),(4,1)):
    best=None
    for w in (1,2,3,5,8,20,100):
      for W in (10,100,1000,10**5):
        for mid in (1,3):
          E=[(i,i+1,1) for i in range(n-2)]+[(n-2,n-1,w),(0,n-1,w),(n-1,n-1,W)]
          if mid>1: E[0]=(0,1,mid)
          P,pi=chain(n,net(n,E),True); u=float(tail(union(P,pi,ts),n)); o=float(tail(law(P,pi,sum(ts)),n))
          if o>0 and (best is None or u/o<best[0]): best=(u/o,w,W,mid)
    print('lazy',ts,'n',n,'min ratio two/one',best)
