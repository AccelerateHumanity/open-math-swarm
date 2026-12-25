from sympy import *
exec(open('check1.py').read().split('for (a,b,c,d)')[0])
def test(a,b,c,d,M=6,N=14):
    A = a**2*b**2*(d+1)**2 - 2*a*b*(2*b**4+b**2*c*(d+1)-(d+1)**3) + b**4*(c**2-4*(2*d+1)) - 2*b**2*c*(d+1)**2 + (d+1)**4
    B = 2*(a**2*b**2*(d+1) + a*b*(3*(d+1)**2-b**2*c) - 2*(b**4+b**2*c*(d+1)-(d+1)**3))
    C = a**2*b**2 + 6*a*b*(d+1) - 2*(b**2*c-3*(d+1)**2)
    D = 2*(a*b+2*(d+1)); F=-(a*b*(d+1)+2*b**4-b**2*c+(d+1)**2); G=2*(b**4-d-1)-a*b
    R = A*x**4+B*x**3+C*x**2+D*x+1
    S = series(sqrt(R),x,0,N).removeO()
    g = series(2*b**4*x/(S+F*x**2+G*x-1),x,0,N-3).removeO()
    ustar=a*b*(d+1)-b**2*c+(d+1)**2
    pts=mult(a,b,c,d,M+2)
    # tails from g by the recursion with claimed alpha,beta
    tail=g; res=[]
    for n in range(M):
        lam = Rational(d,b) if n==1 else (pts[n][1]/pts[n][0] if n>=2 else None)
        if n>=1:
            k = D+2*(b*lam-(d+1)); u=ustar-2*b**2*pts[n][0]
            T = series((2+k*x)/(1+Rational(1,2)*D*x+u*x**2+S),x,0,N-3-2*n).removeO()
            diff = expand(series(tail-T,x,0,N-4-2*n).removeO())
            res.append((n, simplify(diff)))
        al = 1 if n==0 else (b*lam-(d+1))
        be = 1 if n==0 else -b**2*pts[n+1][0]
        # tail_{n+1} = (1 - al x - 1/tail_n)/(be x^2)
        tail = series(cancel((1-al*x-1/tail)/(be*x**2)),x,0,N-4-2*n).removeO()
    return res
for cur in [(2,5,4,9),(1,1,0,1),(0,3,-1,2),(1,2,1,-1),(1,-1,3,2),(3,2,-2,5)]:
    print(cur, test(*cur))
