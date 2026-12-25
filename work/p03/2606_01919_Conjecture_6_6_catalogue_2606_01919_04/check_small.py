# independent sympy computation of U_k for small k; prints negative coefficients
import sympy as sp
q=sp.symbols('q')
def gb(k,j):
    num=sp.prod([1-q**(k-i) for i in range(j)]); den=sp.prod([1-q**(i+1) for i in range(j)])
    return sp.Poly(sp.cancel(num/den),q)
def U(k):
    r=sp.Poly(0,q)
    for l in range(1,k//2+1): r+=sp.Poly(q**(2*l*(l+1)),q)*gb(k,2*l)
    for l in range(1,k//3+1): r-=(-1)**l*sp.Poly(q**(l*(9*l+5)//2),q)*gb(k,3*l)
    return r
print(U(4).as_expr())
for k in range(1,21):
    c=U(k).all_coeffs()[::-1]; print(k,[(i,x) for i,x in enumerate(c) if x<0])
