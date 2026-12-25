import numpy as np
for T,N in ((10,4000),(20,8000),(20,32000)):
    t=T*np.linspace(0,1,N+1)**2; sh=np.sinh(t); d=np.diff(t)
    cum=lambda y: np.concatenate([[0],np.cumsum((y[1:]+y[:-1])/2*d)])
    I=lambda y: cum(y*sh)[-1]
    p=1/np.cosh(t)**2; p/=I(p**3)**(1/3); old=p
    for k in range(16):
        J=cum(p*p*sh); q=np.zeros_like(t); q[1:]=(J[1:]/sh[1:])**2
        c=cum(q); f=c[-1]-c+q[-1]/2; f/=I(f**3)**(1/3)
        print(T,N,k,'p0 %.8f'%f[0],'dL3 %.3e'%I(abs(f-p)**3)**(1/3)); p=f
