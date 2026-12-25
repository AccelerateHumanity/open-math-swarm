import sys, itertools
from collections import Counter
# ideal I in N^2 given by minimal generators gens; H={0} ∪ I
def make(gens):
    def inI(x): return any(x[0]>=g[0] and x[1]>=g[1] for g in gens)
    def inII(x): return any(x[0]>=g[0]+h[0] and x[1]>=g[1]+h[1] for g in gens for h in gens)
    return inI, inII
def facts(a, atoms):
    # all multisets (sorted tuples of atom indices) summing to a
    res=[]
    def rec(rem, start, cur):
        if rem==(0,0): res.append(tuple(cur)); return
        for i in range(start,len(atoms)):
            u=atoms[i]
            if u[0]<=rem[0] and u[1]<=rem[1]:
                cur.append(i); rec((rem[0]-u[0],rem[1]-u[1]), i, cur); cur.pop()
    rec(a,0,[]); return res
def dist(z,w):
    c=Counter(z); d=Counter(w); g=c&d
    return max(len(z)-sum(g.values()), len(w)-sum(g.values()))
def bottleneck(Z):
    n=len(Z)
    if n<=1: return 0
    edges=sorted((dist(Z[i],Z[j]),i,j) for i in range(n) for j in range(i+1,n))
    p=list(range(n))
    def f(x):
        while p[x]!=x: p[x]=p[p[x]]; x=p[x]
        return x
    comp=n
    for d,i,j in edges:
        a,b=f(i),f(j)
        if a!=b:
            p[a]=b; comp-=1
            if comp==1: return d
def ceq(a, atoms):
    Z=facts(a,atoms); byk={}
    for z in Z: byk.setdefault(len(z),[]).append(z)
    return max(bottleneck(v) for v in byk.values()), len(Z)
if __name__=="__main__":
    gens=eval(sys.argv[1]); M=int(sys.argv[2])
    inI,inII=make(gens)
    atoms=[(x,y) for x in range(M+1) for y in range(M+1) if inI((x,y)) and not inII((x,y))]
    best=0
    for s in range(2,M+1):
      for x in range(s+1):
        a=(x,s-x)
        if not inI(a): continue
        c,n=ceq(a,atoms)
        if c>best: best=c; print("new max",a,c,n,flush=True)
    print("done",best)
