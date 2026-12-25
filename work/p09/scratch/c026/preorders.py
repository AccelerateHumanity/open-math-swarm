# Checks on all small preorders (2605.26916): h-vector = hypermatching count, palindromic, dual-invariant;
# h*(R_tau^vee) via the closed gauge formula: ordinal-sum product and duality; the gauge formula itself against an LP.
import itertools,random,sys
from collections import Counter
import numpy as np
def preorders(n):
    pairs=[(i,j) for i in range(n) for j in range(n) if i!=j]
    for bits in range(1<<len(pairs)):
        r=[[i==j for j in range(n)] for i in range(n)]
        for k,(i,j) in enumerate(pairs):
            if bits>>k&1:r[i][j]=True
        if all(not(r[i][j] and r[j][k]) or r[i][k] for i in range(n) for j in range(n) for k in range(n)): yield r
def ideals(r):
    n=len(r)
    return [I for I in range(1,1<<n) if all(not(I>>f&1 and r[e][f]) or I>>e&1 for e in range(n) for f in range(n))]
def hvec(r):
    n=len(r);Is=ideals(r);h=[0]*(n+1)
    for x in itertools.product(range(n+1),repeat=n):
        if sum(x)<=n and all(sum(x[e] for e in range(n) if I>>e&1)<=bin(I).count('1') for I in Is): h[sum(1 for a in x if a)]+=1
    return tuple(h)
def hm(r):
    n=len(r);S=[0]*(n+1);seen={(0,0)};S[0]=1
    for k in range(1,n+1):
        seen={(A|1<<a,B|1<<b) for A,B in seen for a in range(n) for b in range(n) if r[b][a] and not A>>a&1 and not B>>b&1}
        S[k]=len(seen)
    return tuple(S)
def dual(r): n=len(r);return [[r[j][i] for j in range(n)] for i in range(n)]
def osum(r,s):
    n,m=len(r),len(s)
    return [[(r[i][j] if j<n else True) if i<n else (False if j<n else s[i-n][j-n]) for j in range(n+m)] for i in range(n+m)]
def gauge(r,y):
    n=len(r); z=[max([0]+[y[f] for f in range(n) if r[e][f]]) for e in range(n)]
    return max(z)+sum(z)-sum(y)
def hs(r):
    n=len(r);c=[0]*(n+1)
    for y in itertools.product(range(-n,n+1),repeat=n):
        g=gauge(r,y)
        if g<=n:c[g]+=1
    # sum c_k z^k = h*/(1-z)^n
    for _ in range(n):
        c=[c[i]-(c[i-1] if i else 0) for i in range(n+1)]
    return tuple(c)
def pm(a,b):
    o=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):o[i+j]+=x*y
    return tuple(o)
from scipy.optimize import linprog
def lp(r,y):
    n=len(r);V=[[-(i==e) for i in range(n)] for e in range(n)]+[[I>>i&1 for i in range(n)] for I in ideals(r)]
    return linprog([1]*len(V),A_eq=np.array(V).T,b_eq=y).fun
P={n:list(preorders(n)) for n in range(1,5)}
print({n:len(P[n]) for n in P})
bad=0
for n in P:
    for r in P[n]:
        h=hvec(r)
        if not(h==hm(r)==h[::-1]==hvec(dual(r))): bad+=1
print('h-vector failures',bad)
bad=0
for n in range(1,5):
    for r in P[n] if n<4 else random.Random(1).sample(P[4],60):
        for _ in range(4):
            y=[random.randint(-3,3) for _ in range(n)]
            if abs(lp(r,y)-gauge(r,y))>1e-6:bad+=1
print('gauge formula failures',bad)
H={n:[hs(r) for r in P[n]] for n in P}
print('duality failures',sum(hs(dual(r))!=h for n in P for r,h in zip(P[n],H[n])))
print('product failures',sum(hs(osum(r,s))!=pm(a,b) for n in P for m in P if n+m<=4 for r,a in zip(P[n],H[n]) for s,b in zip(P[m],H[m])))
