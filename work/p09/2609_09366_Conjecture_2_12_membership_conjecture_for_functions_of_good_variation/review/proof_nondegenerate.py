# Extra (not in Lean): h(x)=1+x on (0,1), h(1)=1/4 -- positive, bounded, Riemann integrable,
# not a.e. constant. Check, from the definition in exact arithmetic,
#  (R) (n+1)/4*a_{n+1} = f_{n+1}-f_n - A(n-1) - (7n/4+1)*a_n,  f_n=n^(1-beta)
#  (G) |a_{n+1}| >= 3|a_n|  and |A(n)| >= |a_n|/2   (claimed for every real beta>=1)
from fractions import Fraction as F
from mpmath import mp, mpf
def solve(beta,N,num,d):
    a=[num(0)];A=[num(0)]
    for n in range(1,N+1):
        s=sum((a[k]*(1+num(k)/n) for k in range(1,n)),num(0))
        a.append((num(n)**(-beta)-s)/d); A.append(A[-1]+a[-1])
    return a,A
for b in range(1,9):
    a,A=solve(b,60,F,F(1,4)); f=lambda n:F(n)**(1-b)
    for n in range(1,60):
        assert F(n+1,4)*a[n+1]==f(n+1)-f(n)-A[n-1]-(F(7*n,4)+1)*a[n]
        assert abs(a[n+1])>=3*abs(a[n])
    assert all(abs(A[n])>=abs(a[n])/2 for n in range(1,61))
mp.dps=200
for b in ("1.001","1.5","2.7","30.3"):
    a,A=solve(mpf(b),100,mpf,mpf(1)/4)
    print(b,"min ratio",mp.nstr(min(abs(a[n+1]/a[n]) for n in range(1,100)),8),"A(100)=",mp.nstr(A[100],6))
print("ok")
