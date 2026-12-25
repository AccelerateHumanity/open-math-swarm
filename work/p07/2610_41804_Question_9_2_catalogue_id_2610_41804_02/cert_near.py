"""Ball-arithmetic (Arb via python-flint) certificate for 0<b<=1/20 (trial psi_*), and for the constant sigma_1.
Output: enclosure of a_*, I_*, S; upper bounds for (log s(phat)-log S)/b; lower bound sigma_1."""
import flint, json, sys
from flint import arb, fmpq, ctx
ctx.prec=160
Q=fmpq; N=14; H=arb(1)/20
def hull(a,b): return a.union(b)
def mul(a,b,n): return sum((a[i]*b[n-i] for i in range(n+1)),arb(0))
def powser(f,e,n):   # f^e coefficients 0..n-1, f[0]>0
    g=[f[0]**e]
    for k in range(1,n):
        g.append(sum(((e*i-(k-i))*f[i]*g[k-i] for i in range(1,k+1)),arb(0))/(k*f[0]))
    return g
def conv(a,b,n): return [mul(a,b,k) for k in range(n)]
def base(R,n):   # Taylor coefficients in x at R=e^x
    e=[R]; 
    for k in range(1,n): e.append(e[-1]/k)
    o=[2*c for c in e]; o[0]=o[0]+1
    ir=[1/R]
    for k in range(1,n): ir.append(-ir[-1]/k)
    e2=[R*R]
    for k in range(1,n): e2.append(e2[-1]*2/k)
    return e,o,ir,e2
def flow(v0,J0,B,n):
    e,o,ir,e2=B; rk=conv(e2,powser(o,arb(-3)/2,n),n)
    v=[v0];J=[J0]
    for k in range(n-1):
        JJ=[mul(J,J,i) for i in range(k+1)]; vv=[mul(v,v,i) for i in range(k+1)]
        v.append(-mul(JJ,ir,k)/(k+1)); J.append(mul(rk,vv,k)/(k+1))
    return v,J
def Mser(s,R,B,n):   # circle mean of rho^s, as series in x
    e,o,ir,e2=B
    if s==0: return [arb(1)]+[arb(0)]*(n-1)
    s=arb(s); o12=powser(o,arb(-1)/2,n+0)
    f=list(e); f[0]=f[0]+1
    z=conv(f,o12,n); zx=[(k+1)*z[k+1] for k in range(n-1)]
    sh2inv=conv([ir_*1 for ir_ in conv(ir,ir,n)],o,n)
    y=(1-z[0])/2
    M=[y.hypgeom_2f1(s,1-s,1)]
    w=[-(s*(1-s)/2)*y.hypgeom_2f1(s+1,2-s,2)*(R*R/(1+2*R))]
    zs=conv(zx,sh2inv,n-1)
    for k in range(n-1):
        M.append(mul(zs,w,k)/(k+1)); w.append(s*(s-1)*mul(zx,M,k)/(k+1))
    return M
X0=arb(-10); NS=490   # x from -10 to 14.5
def start(a):   # enclosure at r=e^{-10}
    r=X0.exp(); vl=a-a**4*r**3/12
    Jb=lambda v,kk: v*v*(r**2/2-r**3+kk)
    lo=Jb(vl,arb(15)/8*r**4-arb(7)/2*r**5); hi=Jb(a,arb(15)/8*r**4)
    return hull(vl,a),hull(lo,hi)
def run(a,specs=None):
    """specs: list of ('E',p) or ('D',q); returns final state and integrals over [e^-10,R0]"""
    v,J=start(a); I=[arb(0)]*len(specs or [])
    for j in range(NS):
        x=X0+H*j; R=x.exp(); Rb=hull(R,(x+H).exp())
        Jm=J+H*(Rb*Rb*(1+2*Rb)**(-arb(3)/2)).upper()*v*v
        Jb=hull(J,Jm); vb=hull(v,v-H*Jm*Jm/R)
        if not (vb>0): return ('cross' if v<J*J/R else '?'),v,J,R,I
        B=base(R,N); Bb=base(Rb,N+1)
        c=flow(v,J,B,N); cb=flow(vb,Jb,Bb,N+1)
        if specs:
            for i,(typ,e,s) in enumerate(specs):
                def G(vv,JJ,BB,RR,n):
                    ee,o,ir,e2=BB
                    M=Mser(s,RR,BB,n)
                    sh=conv(ee,powser(o,arb(-1)/2,n),n); w=conv(conv(sh,ee,n),powser(o,arb(-1),n),n)
                    if typ=='E': g=powser(conv(JJ,conv(ir,powser(o,arb(1)/2,n),n),n),2*arb(e),n)
                    else: g=powser(vv,arb(e),n)
                    return conv(conv(g,M,n),w,n)
                n=10
                g=G(c[0][:n],c[1][:n],[q[:n] for q in B],R,n); gb=G(cb[0][:n+1],cb[1][:n+1],[q[:n+1] for q in Bb],Rb,n+1)
                I[i]=I[i]+sum((g[k]*H**(k+1)/(k+1) for k in range(n)),arb(0))+gb[n]*H**(n+1)/(n+1)
        v,J=[sum((q[k]*H**k for k in range(N)),arb(0))+qb[N]*H**N for q,qb in zip(c,cb)]
        R=(x+H).exp()
        P=J**3/R+R*R*(1+2*R)**(-arb(3)/2)*v**3-J*v
        if R>1:
            if P<0 : return 'slow',v,J,R,I
            if v<J*J/R: return 'cross',v,J,R,I
    return 'open',v,J,R,I
def tail_J(J,R): return (J.upper()**(-3)-2*arb(2).sqrt()*R**(-arb(3)/2))**(-arb(1)/3)
if __name__=='__main__':
    lo,hi=Q(2188,1000),Q(2189,1000)
    assert run(arb(lo))[0]=='slow' and run(arb(hi))[0]=='cross'
    while True:
        m=(lo+hi)/2; t=run(arb(m))[0]
        if t=='slow': lo=m
        elif t=='cross': hi=m
        else: break
        if hi-lo<Q(1,10**14): break
    # last two decided points bracket a_*
    a=hull(arb(lo),arb(hi)); print('a_* in',a,'width',float(hi-lo),flush=True)
    bs=[Q(-1,100),Q(0),Q(1,100),Q(2,100),Q(3,100),Q(4,100),Q(5,100)]
    pr=[3/(2-b) for b in bs]; qr=[3/(1-b) for b in bs]
    specs=[('E',p,3-2*p) for p in pr[1:]]+[('D',q,3-q) for q in qr]
    st,v,J,R,I=run(a,specs)
    print('state at R0',st,v,J,R,flush=True)
    # small branch at R0: r v <= 2 J^2 and 4 K J^3 < 1/2
    assert st=='open' and R*v<2*J*J and 4*(1+2*R)**(-arb(3)/2)*J**3<arb(1)/2
    Ji=tail_J(J,R); r=X0.exp(); out=[]
    t0=(1+2*R).log()/2
    for (typ,e,s),i in zip(specs,I):
        e_=arb(e);s_=arb(s)
        # head 0<r<e^-10 : t<=r, rho^s-mean <= cosh^{|s|}, |psi'|<= a^4 t^2 ; crude upper bounds
        hd=(1+r)*2*r*r*((a.upper()**4*r*r)**e_ if typ=='E' else a.upper()**e_)
        # tail: sinh>=e^t/2*(1-e^{-2t0}); |psi'|=(J/sinh)^2; psi<=Jinf^2/r, r>=e^{2t}/2*(1-e^{-2t0}); mean<=e^{|s|t}
        q0=1-1/(1+2*R); dec=2*e_-1-abs(s_)
        tl=((2*Ji/q0)**(2*e_) if typ=='E' else (2*Ji*Ji/q0)**e_)*(-dec*t0).exp()/dec
        # lower tail bound for E: J>=J(R0), sinh<=e^t/2, mean of rho^s >= 4^{-|s|}e^{|s|t} (Jensen; s<=0 for E)
        lw=((2*J)**(2*e_)/2*q0*4**(-abs(s_))*(-dec*t0).exp()/dec).lower() if typ=='E' else arb(0)
        out.append(i+hull(arb(0),hd.upper())+hull(lw,(tl/2).upper()))
    for q,o in zip(specs,out): print(q,o)
    I0=out[0]; print('I_* via E',out[0],' via D',out[7])
    S=(4*arb.pi()**2*out[0])**(arb(1)/3); print('S=s(3/2) in',S)
    tw=(4*arb.pi()**2).log()
    n1=[None]+[(tw+out[i].log())/arb(pr[i+1]) for i in range(6)]
    n2=[(tw+out[6+i].log())/arb(qr[i]) for i in range(7)]
    lS=n1[1]-n2[1]
    worst=None
    allb=True
    for j in range(1,6):
        b0,b1=bs[j],bs[j+1]
        for b,n in ((b0,n1[j]),(b1,n1[j+1])):
            if b==0: continue
            sl=(n2[j]-n2[j-1])/arb(bs[j]-bs[j-1]); up=n-(n2[j]+sl*arb(b-b0))
            allb&=bool(up-lS<-arb('0.1653')*arb(b)); print('b=%s cell %d: (log s - log S)/b <='%(b,j),((up-lS)/arb(b)).upper().str(8))
    print('ALL slopes < -0.1653:',allb)
