# Numerical check of corrected Conjectures 2,3,4 of arXiv 2306.05025
from sympy import *
x=symbols('x')
def coeffs(a,b,c,d,N):
    A = a**2*b**2*(d+1)**2 - 2*a*b*(2*b**4+b**2*c*(d+1)-(d+1)**3) + b**4*(c**2-4*(2*d+1)) - 2*b**2*c*(d+1)**2 + (d+1)**4
    B = 2*(a**2*b**2*(d+1) + a*b*(3*(d+1)**2-b**2*c) - 2*(b**4+b**2*c*(d+1)-(d+1)**3))
    C = a**2*b**2 + 6*a*b*(d+1) - 2*(b**2*c-3*(d+1)**2)
    D = 2*(a*b+2*(d+1))
    F = -(a*b*(d+1)+2*b**4-b**2*c+(d+1)**2)
    G = 2*(b**4-d-1)-a*b
    R = A*x**4+B*x**3+C*x**2+D*x+1
    s = series(sqrt(R),x,0,N+3).removeO()
    g = series(2*b**4*x/(s+F*x**2+G*x-1),x,0,N+1).removeO()
    return [Rational(g.coeff(x,k)) for k in range(N+1)], R
def mult(a,b,c,d,N):
    # points kP, k=1..N, P=(0,0) on y^2+axy+by=x^3+cx^2+dx
    pts=[None,(Rational(0),Rational(0))]
    for k in range(2,N+1):
        X,Y=pts[-1]
        if X==0:  # P+P or P + (-P)
            if Y==0:
                lam = Rational(d - 0, b)  # tangent at (0,0): (3x^2+2cx+d - a y)/(2y+ax+b)
            else:
                pts.append('O'); break
        else:
            lam = Y/X
        X3 = lam**2 + a*lam - c - X
        Y3 = -(lam+a)*X3 - b - lam*X3 + lam*X3  # placeholder
        # line y=lam x through (0,0) since P=(0,0); third point x=X3, y=lam X3; negate: -y - a x - b
        Y3 = -lam*X3 - a*X3 - b
        pts.append((X3,Y3))
    return pts
def hankel(seq,n):  # paper: h_n = det (a_{i+j})_{0<=i,j<=n}
    return Matrix(n+1,n+1,lambda i,j: seq[i+j]).det()
def hstar(seq,n):
    return Matrix(n+1,n+1,lambda i,j: seq[i+j] if i<n else seq[i+j+1]).det()
for (a,b,c,d) in [(2,5,4,9),(1,1,0,1),(0,3,-1,2),(1,2,1,-1),(1,-1,3,2)]:
    N=14
    seq,R = coeffs(a,b,c,d,N)
    pts = mult(a,b,c,d,9)
    h=[hankel(seq,n) for n in range(7)]
    hs=[hstar(seq,n) for n in range(7)]
    ht=[h[n]/Rational(b)**(n*n-2*n) for n in range(7)]
    print((a,b,c,d),'seq',seq[:8]); print(' htilde',ht)
    # Somos
    e=a*b*d-b*b*c+d*d
    print(' somos n>=4:',[ht[n]*ht[n-4]-(b*b*ht[n-1]*ht[n-3]+e*ht[n-2]**2) for n in range(4,7)])
    # x((n+1)P) = -(1/b^2) h_{n-1}h_{n+1}/h_n^2 for n>=1
    print(' conj3x:',[pts[n+1][0] + h[n-1]*h[n+1]/(b*b*h[n]**2) for n in range(1,6)])
    print(' conj3y:',[pts[n+1][1] + (h[n-1]*h[n+1]/(b**3*h[n]**2))*(hs[n+1]/h[n+1]-hs[n]/h[n]+d+1) for n in range(1,5)])
