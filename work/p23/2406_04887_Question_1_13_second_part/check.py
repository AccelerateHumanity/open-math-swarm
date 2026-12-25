# Checks: (a) kp(D) <= kp(T) for a tournament completion T of D; (b) max kp for small n;
# (c) KP <=> transitive for tournaments; (d) kp(Paley_7)=3, kp(Paley_11)=4.
import itertools, random
def analyse(n, adj):
    N=1<<n
    has=[False]*N
    for S in range(N):
        V=[v for v in range(n) if S>>v&1]
        K=S
        while True:   # all subsets K of S
            ks=[v for v in V if K>>v&1]
            if all(not adj[v]&K for v in ks) and all(adj[v]&K for v in V if not K>>v&1): has[S]=True;break
            if K==0: break
            K=(K-1)&S
    kp=[False]*N
    for S in range(N):
        kp[S]=has[S] and all(kp[S&~(1<<v)] for v in range(n) if S>>v&1)
    return kp
def num(n,kp):
    N=1<<n; f=[0]*N
    for S in range(1,N):
        low=S&-S; b=99; P=S
        while P:
            if P&low and kp[P]: b=min(b,1+f[S&~P])
            P=(P-1)&S
        f[S]=b
    return f[-1]
def build(n,code):
    a=[0]*n
    for (u,v),c in zip(itertools.combinations(range(n),2),code):
        if c&1:a[u]|=1<<v
        if c&2:a[v]|=1<<u
    return a
def comp(n,code): return build(n,[1 if c in(0,1,3) else 2 for c in code])
def acyclic(n,a,S):
    while S:
        s=[v for v in range(n) if S>>v&1 and not a[v]&S]
        if not s:return False
        S&=~(1<<s[0])
    return True
random.seed(1)
for n in range(1,8):
    m=n*(n-1)//2
    codes=itertools.product(range(4),repeat=m) if n<=4 else (tuple(random.choice((0,1,2,3,1,2)) for _ in range(m)) for _ in range({5:3000,6:800,7:200}[n]))
    best=0;cnt=0
    for c in codes:
        kd=num(n,analyse(n,build(n,c))); t=comp(n,c); kt=analyse(n,t); nt=num(n,kt)
        assert kd<=nt; assert all(kt[S]==acyclic(n,t,S) for S in range(1<<n))
        best=max(best,kd,nt);cnt+=1
    print(n,"exhaustive" if n<=4 else "sampled",cnt,"max kp seen",best)
for n in (5,6):   # all tournaments: by the reduction, this is the exact maximum
    print(n,"max over all tournaments",max(num(n,[acyclic(n,a,S) for S in range(1<<n)]) for a in (build(n,c) for c in itertools.product((1,2),repeat=n*(n-1)//2))))
for p in (7,11):
    q={x*x%p for x in range(1,p)}; a=[sum(1<<v for v in range(p) if (v-u)%p in q) for u in range(p)]
    print("Paley",p,num(p,[acyclic(p,a,S) for S in range(1<<p)]))
