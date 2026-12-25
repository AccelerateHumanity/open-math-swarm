from mpmath import *; mp.dps=40
B=lambda k: binomial(2*k,k)*binomial(3*k,k)
A=[fsum(mpf((-1)**k*k**j)/(k**5*(2*k-1)**4*B(k)) for k in range(1,80)) for j in range(5)]
t=180*zeta(5)-mpf(56)/3*pi**2*zeta(3)
print(pslq(A+[zeta(5),pi**2*zeta(3)],maxcoeff=10**5,maxsteps=10**6))
S0=[17,-136,480,-640,560]
r=t-fsum(c*a for c,a in zip(S0,A))
print('resid',r)
# single coefficient change
for j in range(5): print(j, r/A[j])
# pairs
import itertools
for j,l in itertools.combinations(range(5),2):
    rel=pslq([r,A[j],A[l]],maxcoeff=2000,maxsteps=10**5); print(j,l,rel)
# g3''' direct
g3=lambda x:(27*x*x+18*x+2)*gamma(3*x+1)**2/((2*x+1)*mpf(729)**x*gamma(x+1)**4*gamma(2*x+1))
mp.dps=30
s=nsum(lambda k: diff(g3,k,3),[0,inf])
L3=(zeta(2,mpf(1)/3)-zeta(2,mpf(2)/3))/9
print('g3 third',s, 1456*L3, s/L3)
