# Independent recheck for the proof review: exact rational bounds, partial sums, WZ equations, limits.
from fractions import Fraction as Fr
from math import comb
from mpmath import mp, mpf, sqrt, log, pi, rf, gamma, diff
import sympy as sp
mp.dps=60
N=150
H=[Fr(0)]
for m in range(1,3*N+1): H.append(H[-1]+Fr(1,m))
def a(k): return Fr(comb(2*k,k)**2*comb(3*k,k),(-12)**(3*k))
def b(k,s): return (51*k+7)*(3*H[3*k]-7*H[k])+s*Fr(180*k+93,2*k+1)
S=Fr(0);ok=True
for k in range(N):
    A,B=a(k),b(k,-1); t=A*B
    ok&=abs(A)<=Fr(2,27)**k and abs(B)<=459*k*k+63*k+93
    if k: ok&=459*k*k+63*k+93<=138*Fr(9,2)**k and t<=138*Fr(1,3)**k
    S+=t; ok&=S<=-24-69*Fr(1,3)**k
    if k<4: print(k,t,float(t),float(S))
print("all bounds exact for k<",N,ok)
f=lambda q: mpf(q.numerator)/q.denominator
rhs=36*sqrt(3)*log(108)/pi
P=sum(a(k)*b(k,1) for k in range(60)); print("printed",mp.nstr(f(S),20),"rhs",mp.nstr(rhs,20),"corrected-rhs",mp.nstr(f(P)-rhs,5))
A3=sum(a(k)*((51*k+7)*(H[2*k]+H[k])-Fr(39*k+21,2*k+1)) for k in range(60))
print("(3.3)",mp.nstr(f(A3)+36*sqrt(3)*log(3)/pi,5))
# WZ symbolically, own shift ratios
n,k=sp.symbols('n k')
h=sp.Rational(1,2);T=sp.Rational(1,3)
Wn=(h+k/2+n)*(1+k/2+n)*(1+k+n)*(n+1)
# (1/2+k/2)_n(1+k/2)_n = 4^-n (1+k)_{2n}
rW=((1+k+2*n)/(1+k))*((1+k+n)/(1+k))   # W(n,k+1)/W(n,k)
def D(t): return (t+k)*(1-t+k)/(1+k)**2
R1=((51*n+7)*(2*n+1)+k*(90*n+24*k+28))/(2*n+k+1); S1=16*n*(6*n-3*k-2)/(2*n-2*k-1)
R2=((51*n+7)*(2*n+1)+k*(114*n+36*k+37))/(2*n+k+1); S2=-9*n*(6*n**2+30*n*k+13*n-7*k-3)/((3*k+1)*(3*k+2))
q=-sp.Rational(1,16)
n1=q*(h-k+n)*(h+k+n)*(T+n)*(2*T+n)/Wn
k1=((-h-k)/(n-h-k))*((h+k+n)/(h+k))/rW*D(T)
n2=q*(h+n)*(h+2*k+n)*(T+k+n)*(2*T+k+n)/Wn
k2=((h+2*k+n)*(h+2*k+1+n)/((h+2*k)*(h+2*k+1)))*((T+k+n)*(2*T+k+n)/((T+k)*(2*T+k)))/rW*D(sp.Rational(1,4))
for R,SS,rn,rk in((R1,S1,n1,k1),(R2,S2,n2,k2)):
    print("WZ",sp.simplify(sp.together(rn*SS.subs(n,n+1)-SS-(rk*R.subs(k,k+1)-R))))
    print("R'(0)-ish",sp.factor(sp.diff(R,k).subs(k,0)),sp.factor(R.subs(k,0)))
def B(i,n,x):
    x=mpf(x);W=rf(.5+x/2,n)*rf(1+x/2,n)*rf(1+x,n)*rf(1,n)
    t=mpf(1)/3 if i==1 else mpf(1)/4
    dd=gamma(t+x)*gamma(1-t+x)/gamma(t)/gamma(1-t)/gamma(1+x)**2
    if i==1: num=rf(.5-x,n)*rf(.5+x,n)*rf(mpf(1)/3,n)*rf(mpf(2)/3,n);R=((51*n+7)*(2*n+1)+x*(90*n+24*x+28))/(2*n+x+1)
    else: num=rf(mpf(.5),n)*rf(.5+2*x,n)*rf(mpf(1)/3+x,n)*rf(mpf(2)/3+x,n);R=((51*n+7)*(2*n+1)+x*(114*n+36*x+37))/(2*n+x+1)
    v=mpf(-1)/16
    return v**n*num/W*dd*R, abs(v**n*num/W), R
for i in (1,2):
    for x in (0,.3,.5,1,2.7,40):
        L=[B(i,m,x) for m in range(220)]
        bd=all(z[1]<=(mpf(1)/4 if i==1 else mpf(1)/2)**m*(1+mpf(10)**-40) and 0<=z[2]<=165*m+44+36*x for m,z in enumerate(L))
        print(i,x,mp.nstr(sum(z[0] for z in L)-12*sqrt(3)/pi,5),bd)
