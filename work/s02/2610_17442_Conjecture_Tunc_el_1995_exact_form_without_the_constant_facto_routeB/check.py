# Independent check: f from a formula-free high-precision Taylor expansion along random lines; F from true eigenvalues.
from mpmath import mp, mpf, log, sin, sqrt, pi, e, diff, cos, exp
import random
mp.dps=60
M=mpf(10028)/10000; K=mpf(1)/10000; w=2000*pi
def phi(a,b): return K/w**3*(-15*(sin(w*a)+sin(w*b))+20*sin(w*(a+b))+2*sin(w*(2*a+b))+2*sin(w*(a+2*b)))
def f(x,y): return -M*(log(x)+log(y))+phi(log(x),log(y))
def F(a,b,c):
    T=a+c; d=sqrt((a-c)**2+4*b*b); return f((T+d)/2,(T-d)/2)
def ratio(g):
    D=[diff(g,0,k,h=mpf(10)**-14) for k in (1,2,3)]
    return D[2]/(2*D[1]**mpf('1.5')), abs(D[0])/sqrt(D[1]), D[1]
x=e**2
r=ratio(lambda t:F(x*(1+t/2),t*e/2,1+t/2)); print("F at diag(e^2,1), rank-one H: ratio",mp.nstr(r[0],15),"D2",mp.nstr(r[2],12))
print("predicted",mp.nstr(-(2*M+K*mpf('29.75')-22*K/w**2)/(2*(M-11*K/w**2)**mpf('1.5')),15))
random.seed(1); best=0; bg=0
for _ in range(1500):
    a=w and 2*pi*random.random()/w; b=2*pi*random.random()/w+random.choice([0,0,1])
    # directions concentrated near the extremal ones e1,e2 as well as uniform
    u=random.choice([(1,random.gauss(0,.01)),(random.gauss(0,.01),1),(random.gauss(0,1),random.gauss(0,1))])
    X,Y=exp(a),exp(b)
    q=ratio(lambda t:f(X*(1+t*u[0]),Y*(1+t*u[1]))); best=max(best,abs(q[0])); bg=max(bg,q[1])
print("f: max ratio over samples",mp.nstr(best,12),"max gradient ratio",mp.nstr(bg,8))
# worst case over cosines, bound used in the proof
import numpy as np
s,t=np.meshgrid(np.linspace(0,2*np.pi,721),np.linspace(0,2*np.pi,721))
print("max of tau30:",(20*np.cos(s)-15*np.cos(t)+16*np.cos(s+t)+2*np.cos(2*s-t)).max())
