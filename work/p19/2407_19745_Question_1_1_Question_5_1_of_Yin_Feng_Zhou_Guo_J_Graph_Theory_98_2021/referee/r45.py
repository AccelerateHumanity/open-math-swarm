from counts import *
def newton(g,N0,deg):
    v=[g(N0+i) for i in range(deg+1)];c=[]
    while v: c.append(v[0]); v=[q-p for p,q in zip(v,v[1:])]
    return c
for r in (4,5):
    ok=True
    for d in range(2,2*r+1):
        for cy in parts(d,2):
            if cy==(3,): continue
            c=newton(lambda n:M((3,),(),n,n,r)-M(cy,(),n,n,r),max(8,d),r+3)
            if c[0]<=0 or min(c)<0: ok=False; print('FAIL',r,cy,c)
    print('r',r,'3-cycles unique max for all n>=8:',ok)
for n,r in ((5,4),(6,4),(6,5),(7,4),(7,5)):
    print(n,r,sorted(((M(cy,(),n,n,r),cy) for d in range(2,n+1) for cy in parts(d,2)),reverse=True))
