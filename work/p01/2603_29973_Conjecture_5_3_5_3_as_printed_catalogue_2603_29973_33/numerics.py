from mpmath import *
mp.dps=40
def g(x): return (27*x*x+18*x+2)*gamma(3*x+1)**2/((2*x+1)*mpf(729)**x*gamma(x+1)**4*gamma(2*x+1))
L=(zeta(2,mpf(1)/3)-zeta(2,mpf(2)/3))/9
S=lambda a: nsum(lambda k:g(k+a),[0,inf],method='d') if 0 else sum(g(k+a) for k in range(75))
print('L',L)
t=taylor(S,0,6)
for j in range(7): print(j,t[j]*factorial(j))
print('S3/L',t[3]*6/L)
s=0
for k in range(12):
    d=taylor(g,k,3)[3]*6; s+=d; print(k,nstr(d,15),nstr(s,15))
for a in ['0.1','0.25','1/3','1/2','1']:
    a=mpf(eval(a.replace('/','*1.0/'))) if '/' in a else mpf(a)
    print(a,S(a), S(a)/g(a))
