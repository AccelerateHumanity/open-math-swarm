# independent check: Lemma 1, l>=2(a-k), l>=2tau+1 on random connected bipartite graphs
import random,itertools,sys
random.seed(7)
def run(a,b,p):
    while 1:
        E=[(i,a+j) for i in range(a) for j in range(b) if random.random()<p]
        par=list(range(a+b))
        def f(x):
            while par[x]!=x:x=par[x]
            return x
        for u,v in E: par[f(u)]=f(v)
        if len({f(x) for x in range(a+b)})==1: return E
def acyc(E,V):
    par={x:x for x in V}
    def f(x):
        while par[x]!=x:x=par[x]
        return x
    for u,v in E:
        if u in par and v in par:
            x,y=f(u),f(v)
            if x==y:return False
            par[x]=y
    return True
def ell(E,n):
    best=0
    def rec(i,c,deg,par):
        nonlocal best
        best=max(best,c)
        if i==len(E) or c+len(E)-i<=best:return
        u,v=E[i]
        def f(x):
            while par[x]!=x:x=par[x]
            return x
        if deg[u]<2 and deg[v]<2 and f(u)!=f(v):
            d=deg[:];d[u]+=1;d[v]+=1;q=par[:];q[f(u)]=f(v);rec(i+1,c+1,d,q)
        rec(i+1,c,deg,par)
    rec(0,0,[0]*n,list(range(n)));return best
N=0
for t in range(400):
    a=random.randint(2,5);b=random.randint(2,5);E=run(a,b,random.choice([.35,.5,.7]))
    n=a+b;nb=[{u for u,v in E if v==a+j} for j in range(b)]
    df=[]
    for m in range(1,2**a):
        S={i for i in range(a) if m>>i&1};L=sum(len(S&x)>1 for x in nb);df.append((len(S)-L,L))
    k=max(d for d,_ in df);plus=any(d==k and L for d,L in df)
    f=next(r for r in range(n,0,-1) if any(acyc(E,V) for V in itertools.combinations(range(n),r)))
    l=ell(E,n);assert f>=b+k+plus and l>=2*(a-k) and l>=2*(n-f)+1 and n-f<=a-1,(E,a,b);N+=1
print("ok",N)
