"""b in [1/20,1/4]: explicit radial trial functions f=cosh^-k (1+a th^2+g th^4) against S exp(-eta b)."""
import sys
import cert_near as c
from cert_near import *
from fractions import Fraction
c.X0=arb(-9); STEPS=440   # to x=13
def trial_ints(k,a,g,specs):
    k,a,g=arb(k),arb(a),arb(g)
    # sign check: q(y)=k(1+a y+g y^2)-(1-y)(2a+4 g y)>0 and 1+a y+g y^2>0 on [0,1]
    qm=arb(0);fm=arb(0)
    for j in range(200):
        y=hull(arb(j)/200,arb(j+1)/200); f=1+y*(a+g*y); q=k*f-(1-y)*(2*a+4*g*y)
        assert f>0 and q>0; qm=qm.max(q);fm=fm.max(f)
    I=[arb(0)]*len(specs)
    def Gs(R,B,n,specs):
        e,o,ir,e2=B; o12=powser(o,arb(-1)/2,n); f1=list(e);f1[0]=f1[0]+1
        ch=conv(f1,o12,n); sh=conv(e,o12,n); y=conv(conv(e2,powser(f1,arb(-2),n),n),[arb(1)]+[arb(0)]*(n-1),n)
        th=conv(e,powser(f1,arb(-1),n),n)
        t_=1-1/(1+R); th[0]=t_; y[0]=t_*t_   # tighter enclosures of tanh, tanh^2 on boxes
        y2=conv(y,y,n)
        F=[a*u+g*v for u,v in zip(y,y2)];F[0]=F[0]+1
        # q = k F -(1-y)(2a+4g y) = kF -2a +(2a-4g) y +4g y^2
        q=[k*u+(2*a-4*g)*v+4*g*w for u,v,w in zip(F,y,y2)];q[0]=q[0]-2*a
        cm=powser(ch,-k,n); w=conv(conv(sh,e,n),powser(o,arb(-1),n),n)
        d1=conv(conv(cm,th,n),q,n); d0=conv(cm,F,n); out=[]
        q[0]=k*F[0]-(1-y[0])*(2*a+4*g*y[0])
        for typ,ex,s in specs:
            out.append(conv(conv(powser(d1 if typ=='E' else d0,arb(ex),n),Mser(s,R,B,n),n),w,n))
        return out
    n=10
    for j in range(STEPS):
        x=c.X0+H*j;R=x.exp();Rb=hull(R,(x+H).exp())
        g1=Gs(R,base(R,n),n,specs); g2=Gs(Rb,base(Rb,n+1),n+1,specs)
        for i in range(len(specs)):
            I[i]=I[i]+sum((g1[i][m]*H**(m+1)/(m+1) for m in range(n)),arb(0))+g2[i][n]*H**(n+1)/(n+1)
    R=(c.X0+H*STEPS).exp(); t0=(1+2*R).log()/2; r=c.X0.exp(); res=[]
    for (typ,ex,s),i in zip(specs,I):
        ex=arb(ex);sg=abs(arb(s)); dec=k*ex-1-sg; assert dec>0
        amp=(2**k*(qm if typ=='E' else fm))**ex
        res.append(i+hull(arb(0),(amp*(-dec*t0).exp()/dec).upper())+hull(arb(0),(4*r*r*(qm if typ=='E' else fm)**ex).upper()))
    return res
tw=(4*arb.pi()**2).log()
def cell(k,a,g,b0,b1,h):   # upper bounds for log s(phat) at the two ends; the bound is affine in b in between
    P=[3/(2-b0),3/(2-b1)]; q=[3/(1-b0+h),3/(1-b0)]
    r=trial_ints(k,a,g,[('E',p,3-2*p) for p in P]+[('D',u,3-u) for u in q])
    n=[(tw+r[i].log())/arb(P[i]) for i in (0,1)]+[(tw+r[2+i].log())/arb(q[i]) for i in (0,1)]
    sl=(n[3]-n[2])/arb(h)
    return n[0]-n[3], n[1]-n[3]-sl*arb(b1-b0)
if __name__=='__main__':
    eta=arb(sys.argv[1]); S=arb('5.02416','0.0000026'); ok=True
    par={Q(1,20):('1.86','0.48','-0.72'),Q(3,40):('1.82','0.33','-0.64'),Q(1,10):('1.78','0.16','-0.53'),Q(1,8):('1.73','-0.03','-0.38'),
         Q(3,20):('1.70','-0.17','-0.26'),Q(7,40):('1.67','-0.33','-0.13'),Q(1,5):('1.66','-0.48','0.0'),Q(9,40):('1.65','-0.61','0.12')}
    for b0,(k,a,g) in par.items():
        b1=b0+Q(1,40); u=cell(k,a,g,b0,b1,Q(1,100))
        m=[S.log()-eta*arb(b)-v for b,v in zip((b0,b1),u)]
        good=all(z>0 for z in m); ok&=good
        print(b0,b1,[float(v.exp().upper()) for v in u],'margins',[float(z.lower()) for z in m],good,flush=True)
    print('ALL',ok)
