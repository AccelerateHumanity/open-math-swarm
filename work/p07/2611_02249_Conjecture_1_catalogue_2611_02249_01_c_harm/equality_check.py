# equality at tau = tau*_m happens iff sin(pi p j/n) != 0 and cot(pi/n)cot(pi p j/n) = cot(pi p/n)cot(pi j/n)
from mpmath import mp, mpf, pi, cot, sin, cos, exp, im
mp.dps=50
def c(n,m,j,t):
  mu=exp(-2j*pi/n);p=m+1;F=lambda k:sum(mu**(s*k) for s in range(p))
  return 2*sin(pi*p/n)/n*im((1-mu**(p*(j+1)))/(F(j+1)-F(1)+t*(mu**(p*(j+1))-mu**p)))
n,m,j=92,19,16;p=m+1;ts=sin(pi*m/n)/(2*cos(pi/n)*sin(pi*p/n))
print('n=92 m=19 j=16 sum at tau*:',mp.nstr(c(n,m,j,ts)+c(n,m,n-j,ts),10), 'z:',mp.nstr(cot(pi/n)*cot(pi*p*j/n)-cot(pi*p/n)*cot(pi*j/n),10))
for n in range(5,121):
  C=cot(pi/n)
  for p in range(2,(n+1)//2):
    for j in range(2,n//2+1):
      if p*j%n==0 or 2*p>=n: continue
      if abs(C*cot(pi*p*j/n)-cot(pi*p/n)*cot(pi*j/n))<mpf(10)**-35 and not (2*j==n and p%2): print('equality beyond j=n/2: n,m,j =',n,p-1,j)
