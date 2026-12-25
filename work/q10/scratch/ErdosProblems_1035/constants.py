# Checks, in logarithms, the numerical inequalities used in Howe-Huffman-Kohlmeyer-Kruer (12 Dec 2026).
from mpmath import mp, mpf, log, exp, floor
mp.dps=700
D,T,B,C,P0=mpf(10)**24,mpf(10)**60,mpf(10)**70,mpf(10)**122,mpf(10)**180
b,eps,eta=mpf(10)**-6,mpf(10)**-9,mpf(10)**-250
def lse(*x):
    M=max(x); return M+log(sum(exp(t-M) if t-M>-1500 else mpf(0) for t in x))
bad=0
def ck(name,ok):
    global bad
    if not ok: bad+=1; print("FAIL",name)
l2=log(2); w=mpf(99)/100
for n in [mpf(10)**130,mpf(10)**130+1,3*mpf(10)**130,mpf(10)**133,mpf(10)**160,mpf(10)**300]:
    lm=n*l2; ld=-b*n; lq=-10*b*n; lQ=log(2)-lq; lK=log(2)+30*b*n; lDel=3*ld
    # K >= e^{30bn}: Delta*K >= e^{27bn};  logs of logs below
    lDK=27*b*n; llam=n*log(mpf(25)/26)
    ck("d",ld<=log(eps/100)); ck("nd",log(n+1)+ld<=log(mpf(1)/100))
    ck("m(n+1)e-3n",lm+log(n+1)-3*n<log(mpf(1)/100))
    ck("conf1",lK+lse(log(C*n)+llam,-lm)<=lDel); ck("conf2",lK+lse(2*log(n+1),0)-lm<=lDel)
    ck("union", log(2*((n+1)*lm+log(n+1)+10))+lQ < lDK)   # log of the exponents
    ck("5a",log(T*n)+n*log(16)<=n*log(17)); ck("5b",n*log(mpf(16)/17)<-log(10))
    ck("5c",log(32*B*T**3*n**4*mpf(256)**4)+4*n*log(mpf(7)/8)<0)
    ck("alpha>=1/4", lse(log(5),lDel)-lDel>0 and log(mpf(19)/80)+ld>log(5)+lDel)
    ck("columns", log(mpf('.99'))+ld/2>lse(ld,log(2)+lDel)); ck("root d",4*eta*(n+1)<=b*n/2)
    ck("rem0",log(2)-9*b*n<=lDel); ck("ball",(n+1)*b/2<=b*n)
    L=int(floor(log(n)/log(D))); 
    while D**(L+1)<=n: L+=1
    ck("n in top",D**L<=n<D**(L+1))
    small=lse(log(3*(L+1)+2)+3*ld)
    ck("alpha<=1/4",log(mpf(1)-mpf(101)/400)+ld>small)
    lt=lambda i:-100*D**i; lx=lambda i:-mpf(10)**30*D**i
    ck("top xi",lm+lx(L)<0)
    for i in range(L+1):
        t=D**i; M=C*t; G=b*n if i==0 else 4*n*t
        ck("e^{10i}<=t",10*i<=log(t)); ck("clock",log(2)-T*t/16<=lx(i)+lt(i))
        ck("small support",G+4*B*t*(log(t)+ld)<=-6*n)
        ck("t_i<=n",log(t)<=b*n/2)
        if i>=1:
            ck("rem+",log(4)+G+B*t*(log(t)+lq)<=lDel)
            ck("greedy",log(2)+lt(i)<=-t); ck("sum",lt(i)+4*log(B*t*t)<=2*lt(i-1))
            ck("8",log(2)+lx(i-1)<=lt(i)+lt(i-1))
            ck("pref",log(mpf(1)/(1-eta))*P0<=1)
        if i>=2:
            ck("markov",log(M+1)+i-1-P0*(i-1)*t+mpf(10)**160*i*t<=lt(i))
            ck("density",10*(i+1)*M-mpf(10)**160*i*t<=-mpf(10)**150*i*t)
            ck("windows",M*log(1+M*t)-mpf(10)**150*i*t<=lx(i)+lt(i))
ck("48BD^2<=C",48*B*D**2<=C); ck("256^8<=D",mpf(256)**8<=D); ck("2000T<=B",2000*T<=B)
ck("CD eta",C*D*eta<=eps/4); ck("mr",-log(1-4*eps)<=b/2); ck("w",exp(-100)<=1-w)
r=mpf(10)**130; c=eta/2; ck("finite",r*c<=mpf(1)/10 and c<=mpf(1)/100 and 2*(r+1)*c<1)
print("failures:",bad)
