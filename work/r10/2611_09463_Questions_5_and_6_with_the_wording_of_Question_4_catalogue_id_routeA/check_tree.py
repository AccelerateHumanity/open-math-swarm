"""Sanity checks for the tree spaces X_theta (theta=1/q) and for the general construction from Z.
Exact rational arithmetic. Finite truncations only: a test, not a proof."""
from fractions import Fraction as Fr
from math import floor
import random, itertools
random.seed(1)
def g(t):                       # step map g(t)=floor t + (u + u^2)/2, u = frac t ; slopes in [1/2,3/2]
    n=floor(t); u=t-n; return n+(u+u*u)/2
def G(depth,t,q): return g(q**depth*t)/q**depth
bad=0
for q in (2,3,5):
    for _ in range(20000):
        d=random.randrange(5); a=Fr(random.randrange(-4000,4000),random.choice([997,1000,64,81])); b=a+random.choice([Fr(random.randrange(-4000,4000),1000),Fr(random.randrange(-4,5))])
        if floor(abs(a-b))!=floor(abs(G(d,a,q)-G(d,b,q))): bad+=1
        if G(d+1,a/q,q)!=G(d,a,q)/q: bad+=1             # compatibility along the tree
print("step / compatibility failures:",bad)
# whole vectors on a finite tree: norm floors, and c_0-defect F f(s)-F f(s^-)/q <= 3/2 |f(s)-f(s^-)/q|
bad=0
for q in (2,3):
    T=[s for k in range(4) for s in itertools.product(range(3),repeat=k)]
    for _ in range(1500):
        def rnd():
            a={s:Fr(random.randrange(-3000,3000),1000*(1+sum(s)+len(s))) for s in T}; f={}
            for s in T: f[s]=a[s]+(f[s[:-1]]/q if s else 0)
            return f
        f,h=rnd(),rnd(); Ff={s:G(len(s),f[s],q) for s in T}; Fh={s:G(len(s),h[s],q) for s in T}
        if floor(max(abs(f[s]-h[s]) for s in T))!=floor(max(abs(Ff[s]-Fh[s]) for s in T)): bad+=1
        for s in T[1:]:
            if abs(Ff[s]-Ff[s[:-1]]/q)>Fr(3,2)*abs(f[s]-f[s[:-1]]/q): bad+=1
print("vector failures:",bad)
# general construction: line R*phi, E cap line = {+-c}, Z cap line, h_c(t)=k_c(t)-k_c(-t)
def s_(t):
    u=t-floor(t); return min(u,Fr(1,2)-u)/4 if u<Fr(1,2) else Fr(0)
bad=0
for _ in range(300):
    Q=random.choice([1,2,3]); C=[Fr(1)]+[Fr(1,j) for j in random.sample(range(2,7),2)]   # multiples c*phi in E
    zs=[z*Q for z in random.sample(range(1,30),6)]                                         # integers: divisible by all c=1/j
    beta={z:Fr(random.randrange(0,5),4) for z in zs}; beta[zs[0]]=Fr(1)
    def k(c,t):  # c signed
        return max([beta[z]*s_((z/abs(c))*(1 if 1 else 0)*t)/(z/abs(c)) for z in zs])
    def h(c,t): return k(c,t)-k(c,-t)
    for _ in range(20):
        t=Fr(random.randrange(-3000,3000),1009); c=random.choice(C)
        if h(c,c*t)!=c*h(Fr(1),t) or h(c,-c*t)!=-c*h(Fr(1),t) or h(c,t+1)!=h(c,t): bad+=1
        u=t+Fr(random.randrange(1,2000),1009)
        if not (u-t)/2<=u+h(c,u)-t-h(c,t)<=Fr(3,2)*(u-t): bad+=1
    n=zs[0]; t=Fr(1,8*n)
    if h(Fr(1),t)<t/8: bad+=1
print("construction failures:",bad)
