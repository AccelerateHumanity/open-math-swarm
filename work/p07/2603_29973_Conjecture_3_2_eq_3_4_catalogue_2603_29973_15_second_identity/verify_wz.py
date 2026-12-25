# 1. symbolic check of the WZ equation F(n+1,k)-F(n,k)=G(n,k+1)-G(n,k) for the two pairs
# 2. numerical check of sum_n G(n,k)=12 sqrt3/pi for several real k >= 0
# 3. numerical check of the two differentiated identities
from sympy import symbols, Rational as Q, simplify, together
n,k=symbols('n k')
z=Q(-1,16)
R1=lambda n,k:((51*n+7)*(2*n+1)+k*(90*n+24*k+28))/(2*n+k+1)
S1=lambda n,k:16*n*(6*n-3*k-2)/(2*n-2*k-1)
R2=lambda n,k:((51*n+7)*(2*n+1)+k*(114*n+36*k+37))/(2*n+k+1)
S2=lambda n,k:-9*n*(6*n**2+30*n*k+13*n-7*k-3)/((3*k+1)*(3*k+2))
h=Q(1,2);t=Q(1,3)
# B(n+1,k)/B(n,k)
den=(h+k/2+n)*(1+k/2+n)*(1+k+n)*(1+n)
bn1=(h-k+n)*(h+k+n)*(t+n)*(2*t+n)/den
bn2=(h+n)*(h+2*k+n)*(t+k+n)*(2*t+k+n)/den
# B(n,k+1)/B(n,k), using (x+j)_n shifts, (1/2+k/2)_n(1+k/2)_n=(1+k)_{2n}/4^n
den2=((k+1+2*n)/(k+1))*((k+1+n)/(k+1))
bk1=((h-k-1)/(h-k-1+n))*((h+k+n)/(h+k))/den2*(t+k)*(2*t+k)/(1+k)**2
bk2=((h+2*k+n)*(h+2*k+1+n)/((h+2*k)*(h+2*k+1)))*((t+k+n)/(t+k))*((2*t+k+n)/(2*t+k))/den2*(Q(1,4)+k)*(Q(3,4)+k)/(1+k)**2
for R,S,bn,bk in((R1,S1,bn1,bk1),(R2,S2,bn2,bk2)):
    print("WZ residual:", simplify(together(bk*R(n,k+1)-R(n,k)-z*bn*S(n+1,k)+S(n,k))))
from mpmath import mp,mpf,rf,gamma,sqrt,pi,log,diff,nstr
mp.dps=50
def D(a,k): return gamma(a+k)*gamma(1-a+k)/(gamma(a)*gamma(1-a)*gamma(1+k)**2)
def f1(k): return D(mpf(1)/3,k)*sum(mpf(-1)**n/mpf(16)**n*rf(.5-k,n)*rf(.5+k,n)*rf(mpf(1)/3,n)*rf(mpf(2)/3,n)/(rf(.5+k/2,n)*rf(1+k/2,n)*rf(1+k,n)*rf(1,n))*R1(n,k) for n in range(120))
def f2(k): return D(mpf(1)/4,k)*sum(mpf(-1)**n/mpf(16)**n*rf(.5,n)*rf(.5+2*k,n)*rf(mpf(1)/3+k,n)*rf(mpf(2)/3+k,n)/(rf(.5+k/2,n)*rf(1+k/2,n)*rf(1+k,n)*rf(1,n))*R2(n,k) for n in range(190))
C=12*sqrt(3)/pi
for x in ('0','0.3','0.5','1','2.7','7.25'):
    x=mpf(x); print(x, nstr(f1(x)-C,5), nstr(f2(x)-C,5))
H=lambda m:sum(mpf(1)/j for j in range(1,m+1))
a=lambda m:mpf(-1)**m/mpf(16)**m*rf(.5,m)*rf(mpf(1)/3,m)*rf(mpf(2)/3,m)/rf(1,m)**3
e1=sum(a(m)*(-(51*m+7)*(H(2*m)+H(m))+mpf(39*m+21)/(2*m+1)) for m in range(60))
e2=sum(a(m)*((51*m+7)*(3*H(3*m)+3*H(2*m)-4*H(m))+mpf(63*m+30)/(2*m+1)) for m in range(60))
print(nstr(e1-C*3*log(3),5), nstr(e2-C*6*log(2),5))
