# checks the reduction: sign and exact value of the pair sum versus the polynomial Phi
import numpy as np, cmath, math, random
def cot(a): return math.cos(a)/math.sin(a)
worst=0;cnt=0
for n in range(5,60):
  th=math.pi/n; mu=cmath.exp(-2j*th)
  for m in range(1,n):
    p=m+1
    if 2*p>=n: break
    F=lambda k: sum(mu**(s*k) for s in range(m+1))
    ts=math.sin(m*th)/(2*math.cos(th)*math.sin(p*th))
    for j in range(2,n//2+1):
      if (p*j)%n==0: continue
      for tau in (ts,ts+.3*(1-ts),ts+.77*(1-ts),1):
        c=lambda j:(2/n)*math.sin(p*th)*((1-mu**(p*(j+1)))/(F(j+1)-F(1)+tau*(mu**(p*(j+1))-mu**p))).imag
        S=c(j)+c(n-j)
        C=cot(th);g=cot(p*th);x=cot(j*th);y=cot(p*j*th);t=g-(1-2*tau)*C
        E=C*C+1;L=C*C-g*g+g*t;h=E*(C*y-g*x);r1=t+h/(C+x);r2=t-h/(C-x)
        G=(g+y)*r1/(L*L+r1*r1)+(g-y)*r2/(L*L+r2*r2)
        z=C*y-g*x;k=E/(C*C-x*x)
        Phi=g*t*(L*L+t*t)-4*g*x*k*t*t*z+k*z*z*(L*L-E*g*t-t*t+4*g*k*x*x*t)+2*x*k*k*(t+g*E)*z**3+k*k*E*z**4
        G2=2*Phi/((L*L+r1*r1)*(L*L+r2*r2))
        if abs(G)>1e-7: 
            worst=max(worst,abs(G2/G-1)); cnt+=1
            if cnt%9000==1: print(n,m,j,tau,S,G,S/G*n/C)
print(cnt,worst)
