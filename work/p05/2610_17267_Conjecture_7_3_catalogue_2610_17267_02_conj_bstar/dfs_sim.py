import sys
from math import gcd
sys.setrecursionlimit(10000)
a=1939938
N1=int(sys.argv[1]); N2=int(float(sys.argv[2]))
def pf(x):
    r=[];d=2
    while d*d<=x:
        if x%d==0:
            r.append(d)
            while x%d==0: x//=d
        d+=1
    if x>1: r.append(x)
    return r
nodes=0; fails=0; maxx=0; maxdepth=0
def first(lo,P,s,mod5=True):
    j=-(-lo//P)
    for i in range(5):
        if (P*(j+i))%5==s: return P*(j+i)
    return 10**30
def dfs1(P,s,lo,depth):
    # case 5 !| n : n%5=s, P|n, n>=lo, need x%5==2s%5, gcd(x,P)=1, x<= n//a
    global nodes,fails,maxx,maxdepth
    nodes+=1; maxdepth=max(maxdepth,depth)
    lo2=first(lo,P,s)
    if lo2>=N2: return
    X=lo2//a; r=(2*s)%5
    x=r if r>0 else 5
    while x<=X and gcd(x,P)!=1: x+=5
    if x>X:
        fails+=1; print("fail",P,s,lo2); return
    maxx=max(maxx,x)
    for q in pf(x): dfs1(P*q,s,lo2,depth+1)
def dfs5(P,s,lo,depth):
    # n=5m, m%5=s, P|m, m>=lo; need x' with x'%5 != 2s%5, gcd(x',P)=1, x'<= m//a, x'>=1
    global nodes,fails,maxx,maxdepth
    nodes+=1; maxdepth=max(maxdepth,depth)
    lo2=first(lo,P,s)
    if 5*lo2>=N2: return
    X=lo2//a; bad=(2*s)%5
    x=1
    while x<=X and (gcd(x,P)!=1 or x%5==bad): x+=1
    if x>X:
        fails+=1; print("fail5",P,s,lo2); return
    maxx=max(maxx,x)
    for q in pf(x): dfs5(P*q,s,lo2,depth+1)
for s in range(1,5): dfs1(1,s,N1,0)
print("k1 nodes",nodes,"fails",fails,"maxx",maxx,"depth",maxdepth)
nodes=0
for s in range(0,5): dfs5(1,s,-(-N1//5),0)
print("k5 nodes",nodes,"fails",fails,"maxx",maxx,"depth",maxdepth)
