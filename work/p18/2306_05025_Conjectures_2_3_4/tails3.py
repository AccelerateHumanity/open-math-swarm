from sympy import *
exec(open('check1.py').read().split('for (a,b,c,d)')[0])
def run(a,b,c,d,M=6):
    A = a**2*b**2*(d+1)**2 - 2*a*b*(2*b**4+b**2*c*(d+1)-(d+1)**3) + b**4*(c**2-4*(2*d+1)) - 2*b**2*c*(d+1)**2 + (d+1)**4
    B = 2*(a**2*b**2*(d+1) + a*b*(3*(d+1)**2-b**2*c) - 2*(b**4+b**2*c*(d+1)-(d+1)**3))
    C = a**2*b**2 + 6*a*b*(d+1) - 2*(b**2*c-3*(d+1)**2)
    D = 2*(a*b+2*(d+1)); F=-(a*b*(d+1)+2*b**4-b**2*c+(d+1)**2); G=2*(b**4-d-1)-a*b
    R = expand(A*x**4+B*x**3+C*x**2+D*x+1)
    pts=mult(a,b,c,d,M+3)
    al=lambda n: 1 if n==0 else (-1 if n==1 else b*pts[n][1]/pts[n][0]-(d+1))
    be=lambda n: 1 if n==1 else -b*b*pts[n][0]
    def norm(p,q,r):
        g=gcd(gcd(Poly(p,x),Poly(q,x)),Poly(r,x)).as_expr()
        p,q,r=[cancel(t/g) for t in (p,q,r)]
        # scale so q=-1
        p,q,r=expand(p/(-q)),-1,expand(r/(-q))
        return p,q,r
    U=1-F*x**2-G*x
    p,q,r = norm(2*b**4*x*U, 2*b**4*x, expand(R-U**2))
    out=[]
    for n in range(M):
        out.append((n,Poly(p,x).all_coeffs()[::-1],Poly(r,x).all_coeffs()[::-1],pts[n] if n>=1 else None))
        den=expand(p*p-q*q*R); ip,iq,ir=r*p,-r*q,den
        P2=expand((1-al(n)*x)*ir-ip); Q2=-iq
        p,q,r=norm(P2,Q2,expand(be(n+1)*x**2*ir))
    return out,R,(A,B,C,D,F,G)
o,R,_=run(2,5,4,9)
for n,pc,rc,pt in o:
    print(n,'p=',pc,' r=',rc,' pt=',pt)
