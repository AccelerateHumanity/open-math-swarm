"""Lower bound for sigma_1 (one-dimensional operator T_{b1}, b1=3/8, kappa=2/15), Arb."""
from flint import arb, fmpq, ctx
ctx.prec=80
pi=arb.pi(); b1=arb(3)/8; k=arb(2)/15; p=3/(2+b1); ps=3/(1+b1)
def sob(p):   # sharp Sobolev constant in R^3, 1<p<3 : ||grad f||_p >= sob ||f||_{p*}
    return pi.sqrt()*3**(1/p)*((3-p)/(p-1))**(1-1/p)*((3/p).gamma()*(4-3/p).gamma()/((arb(5)/2).gamma()*2))**(arb(1)/3)
omega=(36*pi)**(arb(1)/3)
def A(X): # X=cosh(t/2); decreasing in X
    return X**(-2*b1)*(-2*b1*k*(1-1/X**2).sqrt()).exp()
if __name__=='__main__':
    # M(t)=2pi int A^{p*} sinh dt = 8 pi int_1^X A^{p*} X dX ; W=2pi sinh A^{1+p*(1-1/p)}, sinh=2X sqrt(X^2-1)
    e=1+ps*(1-1/p); best=None; M=arb(0); h=arb(1)/10000; y=arb(0)   # X=e^y
    n=120000; first=None
    for j in range(n):
        y0=h*j; y1=h*(j+1); X0=y0.exp(); X1=y1.exp()
        lo=2*X0*(X0*X0-1).sqrt() if j else arb(0)
        # A decreasing so A(X1)<=A<=A(X0) ; cell integral of X dX exact
        M1=M+8*pi*A(X0)**ps*(X1*X1-X0*X0)/2     # upper bound for M at X1
        if j: 
            q=2*pi*lo*A(X1)**e/M1.upper()**(arb(2)/3); best=q if best is None else best.min(q)
        M=arb(M1.upper())
    # first cell 0<=y<=h : sinh/( X^2-1)^{2/3} = 2X (X^2-1)^{-1/6}, M<=4 pi (X^2-1)
    X1=h.exp(); q0=2*pi*2*(X1*X1-1)**(-arb(1)/6)*A(X1)**e/(4*pi)**(arb(2)/3); best=best.min(q0)
    # tail X>=Xe: exp(-3/4 k)<=A X^{3/4}<=1 ; M<=M(Xe)+8pi X^{4/11}/(4/11); W>=4 pi X^{10/11} sqrt(1-1/Xe^2) e^{-..}
    Xe=y1.exp(); lowW=4*pi*(1-1/Xe**2).sqrt()*(-2*b1*k*e).exp()
    q1=lowW*Xe**(arb(10)/11)/(M+22*pi*Xe**(arb(4)/11))**(arb(2)/3)   # increasing in X (10/11>8/33)
    print('tail',q1); best=best.min(q1)
    c=arb(best.lower()); s=(2*pi)**(arb(1)/3)*c/omega*sob(p)
    print('c >=',c,'sigma_1 >=',s); S=arb('5.02416','0.0000026')
    print('eta=(8/3) log(S/sigma_1) <=',((S/s).log()*8/3).upper())
