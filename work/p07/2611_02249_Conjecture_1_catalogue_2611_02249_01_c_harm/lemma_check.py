import math, numpy as np
cot=lambda a: math.cos(a)/math.sin(a)
mA=9;mG=9
for n in range(5,400):
  th=math.pi/n;C=cot(th);E=C*C+1
  for p in range(2,n):
    if 2*p>=n: break
    g=cot(p*th)
    for j in range(2,n//2+1):
      if p*j%n==0: continue
      x=cot(j*th);y=cot(p*j*th)
      A=((C*C-g*g)**2*(C*C-x*x)+E*E*(C*C*y*y-g*g*x*x))/C**6
      if A<mA: mA=A;print('A',n,p,j,A)
# core lemma: random parameters satisfying only the hypotheses of the core lemma
r=np.random.default_rng(0);worst=9
for _ in range(200):
  N=10**5;C=1+r.exponential(1,N)*r.choice([.1,1,10]);g=r.random(N)*(C*C-1)/2/C;x=(2*r.random(N)-1)*(C-1);t=(g+C)*r.random(N)**r.choice([1,3])
  y=r.standard_normal(N)*10.**r.uniform(-2,2,N);E=C*C+1;Q=C*C-x*x
  ok=(C*C-g*g)**2*Q+E*E*(C*C*y*y-g*g*x*x)>=0
  Z=E*(C*y-g*x)/Q;L=C*C-g*g+g*t
  a=L*L*(g*t+Z*(C*y-g*x));b=(t-Z*(C+x))*(t+Z*(C-x))*(g*t-Z*(C*y+g*x))
  q=((a+b)/(abs(a)+abs(b)))[ok];worst=min(worst,q.min())
print('core',worst)
