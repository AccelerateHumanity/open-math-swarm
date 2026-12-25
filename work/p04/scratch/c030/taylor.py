# verify coefficient formula c_n and the obstruction for 3<=k<=d
import sympy as sp
from sympy import Rational as R, binomial
t=sp.symbols('t')  # t=1/M
def series_coeffs(d,u,v,N):
    # ((M+u)^d+v)^(1/d) - (M+u), M=1/t; return coeffs of t^n n=0..N
    M=1/t
    expr=((M+u)**d+v)**R(1,d)-(M+u)
    e=sp.series(expr.subs(t,t),t,0,N+1).removeO()
    return [sp.nsimplify(e.coeff(t,n)) for n in range(N+1)]
def cform(d,u,v,n):
    s=0
    for m in range(1,n+2):
        r=n+1-d*m
        if r<0: continue
        s+=binomial(R(1,d),m)*binomial(1-d*m,r)*v**m*u**r
    return sp.nsimplify(s)
for (d,u,v) in [(3,2,5),(3,-1,7),(4,3,-2)]:
    a=series_coeffs(d,u,v,3*d)
    b=[cform(d,u,v,n) for n in range(3*d+1)]
    print(d,u,v, all(sp.simplify(a[n]-b[n])==0 for n in range(3*d+1)))
