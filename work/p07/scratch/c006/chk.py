import re,numpy as np
src=open('order2.py').read().split('for p in')[0]; exec(src)
# trial rho^2/(1+r^2)^2 (=1/(4cosh^2 t')?): finite difference of log s versus the formula in 1D
f=lambda p:np.log(s([2,2,0],p)); print('FD',(f(1.501)-f(1.499))/.002)
t=18*np.linspace(0,1,20001)**2; d=np.diff(t); sh=np.sinh(t); I=lambda y:((y*sh)[1:]+(y*sh)[:-1])@d/2
L=-np.log((1+np.cosh(t))/2)
def F(psi,q):
    N=2*np.pi*I(q**1.5); D=2*np.pi*I(psi**3); lq=np.log(np.where(q>0,q,1))
    return -(4/9)*np.log(N/D)+2/3*I(q**1.5*(lq-2*L))/I(q**1.5)-4/3*I(psi**3*(np.log(psi)-L))/I(psi**3)
c=np.cosh(t); print('1D  L=-log((1+cosh)/2)',F(1/(4*c**2),sh/(2*c**3)))
L=-np.log(c)/1; print('test',F(1/(4*c**2),sh/(2*c**3)))
# direct angular mean of log y on hyperbolic circle about i, radius 1
th=np.linspace(0,2*np.pi,2001)[:-1]; print(np.mean(-np.log(np.cosh(1)-np.sinh(1)*np.cos(th))),-np.log((1+np.cosh(1))/2))
