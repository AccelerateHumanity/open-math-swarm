from mpmath import mp, mpf, sqrt, log, findroot
mp.dps=30
def F(g,p,q):
    # integral of (g-p/x-q/(1-x))_+
    if p==0 and q==0: return g
    B=g+p-q; D=B*B-4*g*p
    if D<=0: return mpf(0)
    r=sqrt(D); a=(B-r)/(2*g); b=(B+r)/(2*g)
    v=g*(b-a)
    if p>0: v-=p*log(b/a)
    if q>0: v-=q*log((1-a)/(1-b))
    return v
def G(p,q):
    lo=(sqrt(p)+sqrt(q))**2; hi=lo+1
    while F(hi,p,q)<1: hi=lo+2*(hi-lo)
    for _ in range(95):
        m=(lo+hi)/2
        if F(m,p,q)<1: lo=m
        else: hi=m
    return hi
if __name__=="__main__":
    one=mpf(1)
    print("rotation D = G(p,G(1,q))-G(1,G(p,q))")
    for p in [0,.01,.1,.3,.6,.9,1,1.1,1.5,2,3.146,5,8,20,100,1000]:
        p=mpf(p); print(float(p),[float('%.4g'%(G(p,G(one,mpf(q)))-G(one,G(p,mpf(q))))) for q in [0,.01,.1,.5,1,2,3.146,10,100,1000,10000]])
