# Checks the explicit subsolution of Part I. V = Y (1+(r^2+D^2)^{s/2})^{-a/s}, s=d/2:
#  -Delta V <= (1+(K/M) D^{2e}) (r^2+D^2)^{sigma/2} V^q,  K=a+s+2, e=min(1,(s-sigma-2)/2)
# with Delta V taken by independent numerical differentiation, for random JL parameters.
import random
from mpmath import mp, mpf, diff
mp.dps=40; random.seed(1)
cnt=0; worst=mpf(-10); worst0=mpf(-10)
while cnt<300:
    N=random.randint(3,40); m=mpf(random.uniform(1.05,4)); sg=mpf(-2+random.choice([.01,.1,1,2])*random.uniform(.05,.99))
    p=m+mpf(10)**random.uniform(-1,2.5)
    a=m*(sg+2)/(p-m); M=N-2-a; d=N-2-2*a
    if M<=0 or d<=0 or d*d<4*(sg+2)*M: continue
    cnt+=1; q=p/m; Y=(a*M)**(1/(q-1)); s=d/2; e=min(mpf(1),(s-sg-2)/2)
    for D in (mpf(0),mpf('1e-3'),mpf('0.1'),mpf(1)):
        V=lambda r: Y*(1+(r*r+D*D)**(s/2))**(-a/s)
        for lr in (-3,-1.5,-.5,0,.3,1,2.5):
            r=mpf(10)**lr
            h=r*mpf('1e-9')
            lap=(V(r+h)-2*V(r)+V(r-h))/h**2+(N-1)/r*(V(r+h)-V(r-h))/(2*h)
            F=(r*r+D*D)**(sg/2)*V(r)**q
            ex=-lap/F-(1+((a+s+2)/M*D**(2*e) if D else 0))
            if D==0: worst0=max(worst0,ex)
            worst=max(worst,ex)
print("sets",cnt,"max excess D=0:",mp.nstr(worst0,5)," all D:",mp.nstr(worst,5)); assert worst<1e-9
