# autonomous 3-component system on one eigenmode: check leading coefficients via mpmath inverse Laplace (Talbot)
import mpmath as mp
mp.mp.dps=30
lam=[1,1.3,0.9]; C=mp.matrix([[.1,-.3,.2],[.25,0,-.3],[-.2,.3,.1]])
def test(al,u0):
    B0=mp.diag(lam)+C; Bi=B0**-1
    def F(i): return lambda s: ((mp.diag([s**a for a in al])+B0)**-1*mp.matrix([s**(a-1)*u for a,u in zip(al,u0)]))[i]
    st=min(a for a,u in zip(al,u0) if u); am=min(al)
    if st<1:
        v=Bi*mp.matrix([u if a==st else 0 for a,u in zip(al,u0)])/mp.gamma(1-st); e=st
    else:
        w=Bi*mp.matrix(u0); v=-Bi*mp.matrix([x if a==am else 0 for a,x in zip(al,w)])/mp.gamma(-am); e=1+am
    for t in (1e3,1e6,1e9): print(al,u0,t,[mp.nstr(mp.invertlaplace(F(i),t,method='talbot')*mp.mpf(t)**e,6) for i in range(3)],'pred',[mp.nstr(x,6) for x in v])
test([.9,.6,.4],[1,1,0]); test([1,.8,.5],[1,0,0]); test([1,1,.7],[1,-2,0])
