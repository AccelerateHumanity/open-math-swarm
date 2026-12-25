from sympy import *
exec(open('tails.py').read().split('p,q,r = 2*b')[0])
p,q,r = 2*b**4*x*(-(F*x**2+G*x-1)), 2*b**4*x, expand(R-(F*x**2+G*x-1)**2)
p,q,r=simp(p,q,r)
for n in range(7):
    if n>=1:
        sc = -q  # make q=-1
        P_=expand(p/sc); Rr=expand(r/sc)
        U=P_.coeff(x,2); q0=Rr.coeff(x,2); q1=Rr.coeff(x,3)
        print(n,'U=',U,' q(0)=',q0,' q1=',q1, ' W=',q1/q0 if q0!=0 else 'inf')
        print('   X_{n-1},Y_{n-1}=',X(n-1),Y(n-1),' X_n,Y_n=',X(n),Y(n), ' bY/X n-1:', b*Y(n-1)/X(n-1) if X(n-1)!=0 else None)
    den=expand(p*p-q*q*R)
    ip,iq,ir = r*p, -r*q, den
    al=alpha(n); be=beta(n+1)
    P2=expand((1-al*x)*ir-ip); Q2=-iq
    p,q,r=simp(P2,Q2,expand(be*x**2*ir))
