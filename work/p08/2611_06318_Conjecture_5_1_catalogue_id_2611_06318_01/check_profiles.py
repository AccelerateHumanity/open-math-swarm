# Forward self-similar profiles (f^m)''+(N-1)/x (f^m)'+alpha f+beta x f'+x^sigma f^p=0, f(0)=b (floating point only).
# Under JL the tail constant c(b)=lim x^{alpha_c} f must be <= A (Part I with Lemma 2.6 of the paper);
# when JL fails and p>p_** one expects c(b)>A for some b (independent of the construction in Part II).
# Integration in t=log x of u=f^m x^a and the flux w=x^{-(N-2-a)} x^{N-1}(f^m)'.
import numpy as np
from scipy.integrate import solve_ivp
def tail(N,m,sg,p,b,X=40.):
    ac=(sg+2)/(p-m); a=ac*m; th=ac*(m-1)+2; be=1/th; al=ac*be; q=p/m; M=N-2-a
    B=b**m; x0=(1e-5*B**(1-q))**(1/(sg+2))
    y0=[x0**a*(B-B**q*x0**(sg+2)/((N+sg)*(sg+2))), -x0**(a+sg+2)*B**q/(N+sg)]
    def rhs(t,y):
        u,w=max(y[0],1e-300),y[1]; X_=np.exp(th*t); f=u**(1/m)
        return [a*u+w, -M*w-u**q-X_*(al*f+be*f*w/(m*u))]
    s=solve_ivp(rhs,(np.log(x0),np.log(X)),y0,method='LSODA',rtol=1e-9,atol=1e-12)
    return max(s.y[0,-1],0)**(1/m), s.success
for (N,m,sg,p) in [(8,2,-1,6),(12,2,-1,20),(9,1.5,-1.2,6),(5,2,-1,9),(6,2,-.5,7),(7,1.5,-.5,4)]:
    ac=(sg+2)/(p-m); a=ac*m; M=N-2-a; d=N-2-2*a; A=(a*M)**(1/(p-m)); jl=d>0 and d*d>=4*(sg+2)*M
    r=[tail(N,m,sg,p,b) for b in A*np.logspace(-.3,.9,25)]
    c=np.array([v[0]/A for v in r])
    print((N,m,sg,p),"JL" if jl else "not JL","d=%.2f"%d,"max c(b)/A = %.7f"%c.max(),"last %.7f"%c[-1],all(v[1] for v in r),flush=True)
