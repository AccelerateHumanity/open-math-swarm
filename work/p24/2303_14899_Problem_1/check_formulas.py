# Finite-size checks of the two analytic inputs of the proof.
from math import gcd,log,pi,sin,tan,exp,cos
z3=1.2020569031595942; z2=pi*pi/6; C=z3/z2
c=6*pi*(z3/(4*z2))**(1/3); print("c*",c, "3 pi (2C)^(1/3)",3*pi*(2*C)**(1/3))
for M in (4,8,32,256):
    t=2*pi/M; T=.5*tan(pi/M)**2*sin(t); print("M",M,"M T^(1/3)",M*T**(1/3),"-> pi")
# log Z in the oblique cone spanned by e=(cos a,sin a), e'=(cos b,sin b) against C det/(l.e l.e')/h^2
a,b=.3,1.4; e=(cos(a),sin(a)); f=(cos(b),sin(b)); mu=(1.0,.7); d=sin(b-a)
m1=mu[0]*e[0]+mu[1]*e[1]; m2=mu[0]*f[0]+mu[1]*f[1]
for h in (.2,.1,.05,.025):
    L=int(30/h/min(m1,m2)); s=0
    for x in range(0,L):
        for y in range(0,L):
            w=h*(mu[0]*x+mu[1]*y)
            if w<30 and e[0]*y-e[1]*x>0 and x*f[1]-y*f[0]>0 and gcd(x,y)==1: s-=log(1-exp(-w))
    print("h",h,"h^2 log Z",h*h*s,"limit",C*d/(m1*m2))
