import random, sys, itertools
from collections import Counter
def run(gens, s, M, cap=3000):
    def inI(x): return any(all(x[i]>=g[i] for i in range(s)) for g in gens)
    def inII(x): return any(all(x[i]>=g[i]+h[i] for i in range(s)) for g in gens for h in gens)
    pts=[p for p in itertools.product(range(M+1),repeat=s) if sum(p)<=M]
    atoms=[p for p in pts if inI(p) and not inII(p)]
    best=0;arg=None
    for a in sorted(pts,key=sum):
        if not inI(a): continue
        res=[]
        def rec(rem,start,cur):
            if len(res)>cap: return
            if not any(rem): res.append(tuple(cur)); return
            for i in range(start,len(atoms)):
                u=atoms[i]
                if all(u[t]<=rem[t] for t in range(s)):
                    cur.append(i); rec(tuple(rem[t]-u[t] for t in range(s)),i,cur); cur.pop()
        rec(a,0,[])
        if len(res)>cap: continue
        byk={}
        for z in res: byk.setdefault(len(z),[]).append(z)
        for Z in byk.values():
            n=len(Z)
            if n<=1: continue
            C=[Counter(z) for z in Z]
            edges=sorted((len(Z[i])-sum((C[i]&C[j]).values()),i,j) for i in range(n) for j in range(i+1,n))
            p=list(range(n)); comp=n
            def f(x):
                while p[x]!=x: p[x]=p[p[x]]; x=p[x]
                return x
            for d,i,j in edges:
                x,y=f(i),f(j)
                if x!=y:
                    p[x]=y; comp-=1
                    if comp==1: break
            if d>best: best,arg=d,a
    return best,arg
if __name__=="__main__":
    random.seed(int(sys.argv[1])); s=int(sys.argv[2]); M=int(sys.argv[3])
    for t in range(int(sys.argv[4])):
        k=random.randint(1,4)
        gens=list(set(tuple(random.randint(0,3) for _ in range(s)) for _ in range(k)))
        gens=[g for g in gens if any(g)]
        if not gens: continue
        b,a=run(gens,s,M)
        if b>=3: print(gens,b,a,flush=True)
    print("end")
