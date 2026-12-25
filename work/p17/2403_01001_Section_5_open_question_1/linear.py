"""Connected linear 3-uniform hypergraphs, n vertices, up to isomorphism-by-degree reduction:
exhaustive backtracking; reports those with an optimal valid burning sequence S
containing no minimum lazy burning set."""
import itertools,sys
n=int(sys.argv[1]); full=(1<<n)-1
C=[sum(1<<x for x in c) for c in itertools.combinations(range(n),3)]
stats=dict(checked=0,bad=0); best=[]
def check(E):
    d=[sum(e>>x&1 for e in E) for x in range(n)]
    if any(d[i]<d[i+1] for i in range(n-1)) or d[-1]==0: return
    R=1
    while True:
        Q=R
        for e in E:
            if e&Q: Q|=e
        if Q==R: break
        R=Q
    if R!=full: return
    stats['checked']+=1
    def st(F):
        G=F
        for e in E:
            r=e&~F
            if r and not r&(r-1): G|=r
        return G
    lazy=[];r=0
    while not lazy:
        r+=1
        for c in itertools.combinations(range(n),r):
            F=s=sum(1<<x for x in c)
            while st(F)!=F: F=st(F)
            if F==full: lazy.append(s)
    L={(0,0)};b=0;opt=[]
    while not opt:
        b+=1; L={(st(F)|1<<x,S|1<<x) for F,S in L for x in range(n) if not F>>x&1}
        opt=[S for F,S in L if F==full]
    f=lambda s:"".join(str(x) for x in range(n) if s>>x&1)
    bad=[S for S in opt if not any(l&S==l for l in lazy)]
    if bad:
        stats['bad']+=1; best.append((len(E),b,r,f(bad[0]),[f(e) for e in E],[f(l) for l in lazy[:6]]))
def rec(i,E):
    check(E) if E else None
    for j in range(i,len(C)):
        if all(bin(C[j]&e).count("1")<2 for e in E): rec(j+1,E+[C[j]])
rec(0,[]); best.sort(); print(n,stats,best[:3])
