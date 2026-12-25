# numerical checks of the series in arXiv 2603.29973, section 3
from mpmath import *
mp.dps=60
b=binomial
def H(n,m=1): return fsum(mpf(1)/mpf(j)**m for j in range(1,n+1))
HT={}
def h(n,m=1):
    if (n,m) not in HT: HT[n,m]= mpf(0) if n<=0 else h(n-1,m)+mpf(1)/mpf(n)**m
    return HT[n,m]
for m in(1,2):
    for n in range(2400): h(n,m)
def S(f,a,N=330): return fsum(f(k) for k in range(a,N))
A=lambda k:b(2*k,k)**2*b(3*k,k); B=lambda k:b(2*k,k)**2*b(4*k,2*k); C=lambda k:b(2*k,k)*b(3*k,k)*b(6*k,3*k)
L=lambda s:(zeta(s,mpf(1)/3)-zeta(s,mpf(2)/3))/mpf(3)**s
l=log; s3=sqrt(3)
T={
'14a':(S(lambda k:A(k)/mpf(-192)**k*((5*k+1)*(h(2*k)-h(k))+mpf(3*k+1)/(2*k+1)),0),4*l(3)/s3/pi),
'14b':(S(lambda k:A(k)/mpf(-192)**k*((5*k+1)*(h(3*k)-h(k))+mpf(4*k+3)/(6*k+3)),0),4/(3*s3*pi)*l(mpf(64)/3)),
'15a':(S(lambda k:A(k)/mpf(-1728)**k*((51*k+7)*(h(2*k)+h(k))-mpf(39*k+21)/(2*k+1)),0),-36*s3*l(3)/pi),
'15b':(S(lambda k:A(k)/mpf(-1728)**k*((51*k+7)*(3*h(3*k)-7*h(k))-mpf(180*k+93)/(2*k+1)),0),36*s3*l(108)/pi),
'16a':(S(lambda k:A(k)/mpf(-8640)**k*((9*k+1)*(h(2*k)-2*h(k))-mpf(27*k+13)/(6*k+3)),0),48*l(3)/sqrt(15)/pi),
'16b':(S(lambda k:A(k)/mpf(-8640)**k*((9*k+1)*(3*h(3*k)-h(k))+mpf(1)/(6*k+3)),0),12/sqrt(15)/pi*l(mpf(320)/243)),
'17a':(S(lambda k:B(k)/mpf(-12288)**k*((28*k+3)*(h(2*k)-h(k))+mpf(20*k+9)/(4*k+2)),0),4*l(432)/s3/pi),
'17b':(S(lambda k:B(k)/mpf(-12288)**k*((28*k+3)*(h(4*k)-h(2*k))+mpf(8*k+5)/(4*k+2)),0),8/s3/pi*l(mpf(16)/3)),
'18':(S(lambda k:B(k)/mpf(-12288)**k*((28*k+3)*(36*h(4*k,2)-9*h(2*k,2)-h(k,2))+mpf(12)/(4*k+1)),0),16*pi/3/s3),
'19':(S(lambda k:C(k)/mpf(-3375)**k*((63*k+8)*(3*h(2*k)-5*h(k))+mpf(198*k+83)/(4*k+2)),0),30*sqrt(15)*l(3)/pi),
'20':(S(lambda k:C(k)/mpf(-96)**(3*k)*((342*k+25)*(3*h(2*k)-7*h(k))+mpf(1122*k+571)/(2*k+1)),0),64*sqrt(6)*l(2**7*3**6)/pi),
'21':(S(lambda k:((21*k-8)*(2*h(3*k-1)-h(k-1))-mpf(4*(27*k-11))/(3*(3*k-1)))/(k**3*b(2*k,k)**3),1),3*zeta(3)),
'22':(S(lambda k:mpf(-27)**(k-1)*((15*k-4)*(9*h(3*k-1,2)-5*h(k-1,2))-mpf(18)/(3*k-1))/(k**3*b(2*k,k)**2*b(3*k,k)),1),9*L(4)),
'23':(S(lambda k:h(k-1,2)/(k**2*b(2*k,k))*(h(2*k)+26*h(k)-mpf(8)/k),1),(34*pi**2*zeta(3)-287*zeta(5))/54),
'24':(S(lambda k:mpf(256)**k*(14*(21*k**3-22*k*k+8*k-1)*(h(2*k-1)-h(k-1))-63*k*k+44*k-8)/(k**7*b(2*k,k)**7),1),mpf(93)/2*zeta(5)+pi**4*l(2)),
}
for k,(x,y) in T.items(): print(k,nstr(x,20),nstr(y,20),nstr(x-y,5))
