"""Independent recheck of the disproof of Conjecture 5.3 (third identity) of arXiv:2603.29973.
Part A: exact rational arithmetic (rigorous given bounds for log 3 and pi).
Part B: direct high-precision evaluation from the Gamma formula (not rigorous)."""
from fractions import Fraction as F
import sympy as sp, mpmath as mp
x=sp.symbols('x')
rho=(3*x+1)**2*(3*x+2)**2/(162*(x+1)**3*(2*x+1)); q=(27*x**2+18*x+2)/(2*x+1)
R=[sp.diff(rho,x,j) for j in range(4)]; Q=[sp.diff(q,x,j) for j in range(4)]
ev=lambda e,k:(lambda r:F(int(r.p),int(r.q)))(sp.Rational(e.subs(x,k)))
# Lean's partial fractions
u=1/(x+1); w=1/(2*x+1); S=sp.Rational
r0=S(1,4)+S(1,324)*w-S(61,162)*u+S(14,81)*u**2-S(2,81)*u**3
r1=-S(2,324)*w**2+S(61,162)*u**2-S(28,81)*u**3+S(6,81)*u**4
r2=S(8,324)*w**3-S(122,162)*u**3+S(84,81)*u**4-S(24,81)*u**5
r3=-S(48,324)*w**4+S(366,162)*u**4-S(336,81)*u**5+S(120,81)*u**6
q0=S(27,2)*x+S(9,4)-w/4; qs=[q0,S(27,2)+w**2/2,-2*w**3,12*w**4]
print('partial fractions ok:',all(sp.simplify(a-b)==0 for a,b in zip([r0,r1,r2,r3]+qs,R+Q)))
class I:
    def __init__(s,a,b=None): s.a=F(a); s.b=F(a if b is None else b)
    def __add__(s,o): return I(s.a+o.a,s.b+o.b)
    def __mul__(s,o):
        if not isinstance(o,I): o=I(o)
        p=[s.a*o.a,s.a*o.b,s.b*o.a,s.b*o.b]; return I(min(p),max(p))
    __rmul__=__mul__
    def m(s): return max(abs(s.a),abs(s.b))
    def f(s): return (float(s.a),float(s.b))
L=6*I(F('1.0986122886'),F('1.0986122887')); P=I(F('3.141592'),F('3.141593')); t=F(10,6)*(P*P)
z10=sum(F(1,n**3) for n in range(1,11)); Z=I(F('1.197'),F('1.2022'))
print('zeta(3) bounds ok:', z10>=Z.a, z10+F(1,220)<=Z.b)
h=[I(1),(-1)*L,L*L+t,(-1)*(L*L*L+3*(L*t)+84*Z)]
for v in h: print('  h^(j)(0)',v.f())
B=[I(1),I(F('-6.59168'),F('-6.59167')),I(F('59.899'),F('59.901')),I(F('-712.71'),F('-712.2'))]
print('step 1 ok:',all(b.a<=a.a and a.b<=b.b for a,b in zip(h,B)))
from math import comb
# sharp: propagate linearly in the initial data to avoid dependency loss
vec=[[F(int(i==j)) for i in range(4)] for j in range(4)]; tot=[F(0)]*4
for k in range(3):
    qk=[ev(e,k) for e in Q]; rk=[ev(e,k) for e in R]
    for j in range(4):
        for i in range(4): tot[i]+=comb(3,j)*qk[3-j]*vec[j][i]
    vec=[[sum(comb(j,a)*rk[j-a]*vec[a][i] for a in range(j+1)) for i in range(4)] for j in range(4)]
def ap(c):
    s=I(0)
    for i in range(4): s=s+c[i]*B[i]
    return s
print('S3 interval',ap(tot).f(),'>=1139:',ap(tot).a>=1139)
for j,c in enumerate([F(1,100),F(2,100),F(4,100),F(8,100)]):
    v=ap(vec[j]); print('  h^(%d)(3)'%j,v.f(),'bound ok:',v.m()<=c/27)
# rho^(j) for k>=3: exact worst cases with 0<=u<=1/4, 0<=w<=1/7
U,W=F(1,4),F(1,7)
print('rho1',float(max(F(61,162)*U**2+F(6,81)*U**4,F(2,324)*W**2+F(28,81)*U**3)),'<=.03')
print('rho2',float(max(F(122,162)*U**3+F(24,81)*U**5,F(8,324)*W**3+F(84,81)*U**4)),'<=.013')
print('rho3',float(max(F(366,162)*U**4+F(120,81)*U**6,F(48,324)*W**4+F(336,81)*U**5)),'<=.01')
print('rho0 upper coefficient of u', float(F(1,324)-F(61,162)+F(14,81)*U),'<0')
c=[F(1,100),F(2,100),F(4,100),F(8,100)]; rb=[F(1,4),F(3,100),F(13,1000),F(1,100)]
print('decay ok:',all(sum(comb(j,a)*rb[j-a]*c[a] for a in range(j+1))<=c[j]/3 for j in range(4)))
print('tail const',float(F('42.75')*c[3]+3*F('13.6')*c[2]+3*F('.01')*c[1]+F('.01')*c[0]),'<=5.5')
six=sum(F(1,(3*j+1)**2)-F(1,(3*j+2)**2) for j in range(6))
print('L bound',float(six+F(1,27*36)),'<=.7815:',six+F(1,27*36)<=F('.7815'),'; 1456*.7815 =',1456*.7815)
# Part B
mp.mp.dps=60
g=lambda y:(27*y**2+18*y+2)*mp.gamma(3*y+1)**2/((2*y+1)*mp.mpf(729)**y*mp.gamma(y+1)**4*mp.gamma(2*y+1))
s=[mp.mpf(0)]*4
for k in range(110):
    d=mp.taylor(g,k,3)
    for j in range(4): s[j]+=d[j]*mp.factorial(j)
    if k in(0,1,2,3): print('  partial sum g3''\'\'\' to k=%d'%k,mp.nstr(s[3],15))
Lv=(mp.zeta(2,mp.mpf(1)/3)-mp.zeta(2,mp.mpf(2)/3))/9
print('sums',[mp.nstr(v,20) for v in s]); print('9sqrt3/(2pi)',mp.nstr(9*mp.sqrt(3)/2/mp.pi,20),'-12sqrt3 pi',mp.nstr(-12*mp.sqrt(3)*mp.pi,20))
print('L',mp.nstr(Lv,20),'1456L',mp.nstr(1456*Lv,15),'S/L',mp.nstr(s[3]/Lv,25))
