# Builds the profile of Part II numerically for one case (p>p_** and one with p<p_**) and checks the
# inequality F''+(N-1)F'/x+x^sigma f^p+alpha f+beta x f' <= 0 on the outer branch, plus the crossing.
import numpy as np
from scipy.integrate import solve_ivp
for (N,m,sg,p) in [(6,2,-.5,7),(3,2,-1,5),(7,1.5,-.5,4)]:
    ac=(sg+2)/(p-m); a=ac*m; q=p/m; M=N-2-a; d=N-2-2*a; k=a*M; Y=k**(1/(q-1)); A=Y**(1/m)
    th=ac*(m-1)+2; be=1/th; al=ac*be
    x0=1e-8                                        # y''+d y'-k y+y^q=0 from V(0)=1
    y0=[x0**a, a*x0**a-x0**(a+sg+2)/(N+sg)]
    ev=lambda s,y:y[0]; ev.terminal=True
    S=solve_ivp(lambda s,y:[y[1],-d*y[1]+k*y[0]-abs(y[0])**q],(np.log(x0),40),y0,rtol=1e-10,atol=1e-14,events=ev,max_step=.02)
    i2=np.argmax(S.y[0]); top=S.y[0][i2]/Y; assert top>1
    mu=(1+(top-1)/2)**(q-1)-1; yy=S.y[0]/(1+mu)**(1/(q-1)); nu=(yy[i2]/Y-1)/2; i1=np.argmax(yy>=Y/2)
    x2=(A**(p-1)*mu/al)**(1/(ac*(p-1)-sg)); x1=x2*np.exp(S.t[i1]-S.t[i2])
    c0=be*A/(m*Y); K=((q-1)*k+2)/(c0*th); C1=th*(th+1)+abs(N-1-2*a)*th+(q-1)*k; Xi=max((C1*K)**(1/th),x2*2)
    rhs=lambda t,v:[v[1],-1-(d+c0*np.exp(th*t))*v[1]-(q-1)*k*v[0]]
    H=solve_ivp(rhs,(np.log(Xi),np.log(x1)),[1+K*Xi**-th,-th*K*Xi**-th],rtol=1e-9,atol=1e-9,method='LSODA')
    tt=np.r_[H.t,np.log(Xi)+np.linspace(0,8,400)]
    h=np.r_[H.y[0],1+K*np.exp(-th*tt[len(H.t):])]; h1=np.r_[H.y[1],-th*K*np.exp(-th*tt[len(H.t):])]
    h2=np.r_[[rhs(t,v)[1] for t,v in zip(H.t,H.y.T)],th*th*K*np.exp(-th*tt[len(H.t):])]
    print('  max|h|=%.3g Xi=%.3g x1=%.3g c0=%.3g K=%.3g'%(np.abs(h).max(),Xi,x1,c0,K))
    eps=min(nu,.4)/np.abs(h).max()
    # residual = Lh + nonlinear remainder; Lh = -1 on the ODE part, explicit formula on x>=Xi
    n=len(H.t); Lh=np.r_[-np.ones(n),(h2+(d+c0*np.exp(th*tt))*h1+(q-1)*k*h)[n:]]
    while True:
        z=eps*h; small=np.abs(z)<1e-5
        with np.errstate(all='ignore'):
            r1=np.where(small,q*(q-1)/2*eps*h*h,((1+z)**q-(1+z))/eps-(q-1)*h)
        ex=Lh+k*r1+c0*np.exp(th*tt)*h1*np.expm1((1/m-1)*np.log1p(z))
        if ex.max()<-.1: break
        eps/=2
    print((N,m,sg,p),"d=%.2f top y/Y=%.4f mu=%.3g x1=%.3g x2=%.3g eps=%.3g max residual=%.3f tail/A-1=%.3g"%(d,top,mu,x1,x2,eps,ex.max(),eps/m))
