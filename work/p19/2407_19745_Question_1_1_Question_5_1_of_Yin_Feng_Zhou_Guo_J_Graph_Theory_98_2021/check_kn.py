"""k=n. (A) 6<=r<=12: termwise inequality E_a(y) < C(d-2,a) Z_r for all types of support d, 3<=d<=2r. m=0.
(B) r=4,5: 3-cycles are the unique maximum for all n>=8 (difference expanded in binomials C(n-N0,j))."""
from exact import *
def Z(r): return E(poly((2,),()),2,r,0)[0]
def newton(f,N0,deg):
    v=[f(N0+i) for i in range(deg+1)];c=[]
    while v: c.append(v[0]); v=[v[i+1]-v[i] for i in range(len(v)-1)]
    return c
for r in range(6,13):
    z=Z(r);fails=[];tight=0;nt=0
    for d in range(3,2*r+1):
        for cy,_ in types(d,0):
            nt+=1
            for a,e in E(poly(cy,()),d,r,0).items():
                q=e/(comb(d-2,a)*z); tight=max(tight,q)
                if e>=comb(d-2,a)*z: fails.append((cy,a,q))
    print('A r',r,'types',nt,'max ratio',round(tight,4),'fails',fails,flush=True)
    # fallback for failing types: compare directly for every n
    for cy in {f[0] for f in fails}:
        d=sum(cy);P=poly(cy,());T=poly((2,),())
        # finite check up to stable start then Newton
        N0=max(r,d)
        g=lambda n:M(T,2,n,n,r)-M(P,d,n,n,r)
        print('   direct',cy,newton(g,N0,2*r+2)[:10],[g(n)>0 for n in range(N0,N0+10)])
for r in (4,5):
    T=poly((3,),());ok=True
    for d in range(2,2*r+1):
        for cy,_ in types(d,0):
            if cy==(3,):continue
            P=poly(cy,())
            g=lambda n:M(T,3,n,n,r)-M(P,d,n,n,r)
            N0=max(8,d); c=newton(g,N0,r+3)
            good=c[0]>0 and min(c)>=0 and all(g(n)>0 for n in range(N0,N0+30))
            if not good: ok=False;print('B fail',r,cy,c)
    print('B r',r,ok)
for n,r in ((5,4),(6,5),(7,4),(7,5)):
    L=sorted([(M(poly(c,()),d,n,n,r),c) for d in range(2,n+1) for c,_ in types(d,0)],reverse=True)
    print(n,r,L)
