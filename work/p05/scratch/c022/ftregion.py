# r-cross-intersecting, unequal biases. Additive coupling: sum p'_i=r-1 => sum mu_{p'_i}(F_i)<=r-1.
# With mu_p<=mu_{p'}^{s}, s=log p/log p'>=1 and s_i proportional to p'_i the product bound follows.
# How much of the region max p_i<=(r-1)/r does this cover? Also sanity test of equi-quadrilateral torus maps.
import numpy as np, math
from scipy.optimize import minimize
rng=np.random.default_rng(0)
h=lambda x:-x*math.log(x)
def solve(p):
    # maximise min_i s_i subject to the optimality system: minimise G(x)=sum over critical simplex; stationarity: x_i log x_i / log p_i equal
    r=len(p);L=[-math.log(a) for a in p]
    # fix index i on either branch; scan c
    best=-1
    def inv(y,br):
        lo,hi=((1/math.e,1-1e-15) if br else (1e-300,1/math.e))
        for _ in range(100):
            m=(lo+hi)/2
            if (h(m)>y)==bool(br): lo=m
            else: hi=m
        return (lo+hi)/2
    k=int(np.argmin(p))
    for br in (1,0):
        c0=math.e*max(L)
        cs=c0*np.exp(np.linspace(1e-9,12,400))
        f=lambda c: sum(inv(L[i]/c,br if i==k else 1) for i in range(r))-(r-1)
        v=[f(c) for c in cs]
        for a,b,x,y in zip(cs,cs[1:],v,v[1:]):
            if x*y<=0:
                for _ in range(60):
                    m=(a+b)/2
                    if (f(m)>0)==(x>0): a=m
                    else: b=m
                xs=[inv(L[i]/a,br if i==k else 1) for i in range(r)]
                best=max(best,min(a*t for t in xs))
    return best
for r in (3,4):
    ok=0;bad=[];N=300
    for _ in range(N):
        p=rng.uniform(0.001,(r-1)/r,r); s=solve(list(p)); ok+=s>=1-1e-9
        if s<1-1e-9: bad.append((round(s,3),p.round(3).tolist()))
    print(r,"covered",ok/N,"uncovered examples",sorted(bad,key=lambda t:t[0])[:5])
# torus: all sublattices of Z^2 of index N in Hermite form, straight-ahead components
def comps(a,b,d):
    # lattice <(a,0),(b,d)>, darts (x,y,dir)
    def red(x,y):
        q=y//d; return ((x-q*b)%a,y-q*d)
    D=[(1,0),(0,1),(-1,0),(0,-1)];seen=set();c=0
    for x in range(a):
        for y in range(d):
            for t in range(4):
                if (x,y,t) in seen: continue
                c+=1;u=(x,y,t)
                while u not in seen: seen.add(u);u=(*red(u[0]+D[t][0],u[1]+D[t][1]),t)
    return c
print("min #cyc(rho) over torus quotients N<=30:",min(comps(a,b,N//a) for N in range(1,31) for a in range(1,N+1) if N%a==0 for b in range(a)))
