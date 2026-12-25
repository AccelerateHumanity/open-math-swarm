from math import *
N=1300000000;X0=3578272;S1=762576;SX=8393241924326;SN=1068630967866261470
k=lambda x:1/log(x)**2
b0,g0=1.22379,1.92898
# step A, worst cases; Y lower bounds in logs
print("kN",k(N)); A=36000
lo=lambda g,kap,A: -log((1-kap)/(1+1/A+2*S1/A**2/g)); up=lambda kap,A: log((1+kap)/(1-1024**2/A**2))
l=[max(lo(1.0,k(N),A),up(k(N),A))]
Y=SN/(1+k(N)); print("Y1",Y); ly=log(Y); b,g=b0,g0
lb=min(b0,2/g0*exp(-l[0])); print("a lower bound: S(36000)<=g0*36000^2/2+S1=",g0*36000*36001/2+S1,"<",(1-k(N))*N)
for j in range(1,12):
    kap=1/ly**2; l.append(-log(1-kap)+1e-8); ly=2*ly+log(.49)
print([round(x,6) for x in l[:5]],"sum",sum(l), "b>=",2/g0*exp(-sum(l)),"g<=",max(g0,2/b0*exp(sum(l)),g0*exp(sum(l))))
# step B
n1,n2=8.41e12,1.06e18
print("B",(1-k(n1))*n1>SX,(1+k(n2))*n2<SN, SX/X0**2+.65/X0, (1-k(n1))/(SX/X0**2+.65/X0))
# step C : worst-case iteration in logs
x,y=log(n1),log(n2); s=log(1.52/sqrt(2)); s0=s
for j in range(1,40):
    t=10.0**j
    nx=2*(x+log(t))+log(.5)   # smallest possible n (S>=.5K^2 approx, .51 really)
    kap=1/nx**2
    loss=max(log(1+kap)-log(1-t**-2), -log(1-kap)+log(1+2*t**-2+1e-12))
    s-=loss; q=y-x
    x2=2*(x+log(t))+log(1.01); y=2*y+log(.49); x=x2
    if j<6: print(j,"loss",loss,"log10 q",(y-x)/log(10),"dev",s,"R",sqrt(2)*exp(s),sqrt(2)*exp(-s))
    assert y-x>(3*(j+1)+1)*log(10) or j<2
print("final",s,sqrt(2)*exp(s),sqrt(2)*exp(-s))
