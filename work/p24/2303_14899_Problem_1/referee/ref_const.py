from mpmath import *
C=zeta(3)/zeta(2); c=6*pi*(C/4)**(mpf(1)/3); print("c*",c,3*pi*(2*C)**(mpf(1)/3))
for M in (8,32,128,1024,10**5):
    M=mpf(M);T=1/mpf(3)
    up=3*(C*sin(2*pi/M)/4)**T*M**T*(2*M*tan(pi/M))**(2*T)
    lo=3*M*(C*sin(2*pi/M)*sin(pi/M)**2)**T
    print(int(M),"lower",nstr(lo,9),"upper",nstr(up,9))
