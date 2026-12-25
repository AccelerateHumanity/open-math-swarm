"""Exact certificate for the polynomial inequality of Lemma 2 (p=4/3, kappa=2/15).
P(x,s) = N*B^3 - 27*(D - Th*x*(1+x^2)*N)^4 >= 0 on [0,1]^2,  theta = s,
D=1+2x^2+9x^4, N=1+3x^2+2 s x, B=4(1-s x)D - N(1-x^2)(1+3x^2), Th=s+kappa(1-s^2).
Also B>=0. Bernstein coefficients with subdivision, exact rational arithmetic."""
import sympy as sp
from fractions import Fraction as Fr
from math import comb
x,s=sp.symbols('x s'); k=sp.Rational(2,15)
D=1+2*x**2+9*x**4; N=1+3*x**2+2*s*x; B=4*(1-s*x)*D-N*(1-x**2)*(1+3*x**2); Th=s+k*(1-s**2)
P=sp.expand(N*B**3-27*(D-Th*x*(1+x**2)*N)**4)
Q=P; fac=[]
for f in (x,x,x,1-s,1-s,1-s):
    q,r=sp.div(sp.Poly(Q,x,s),sp.Poly(f,x,s))
    if r.is_zero: Q=q.as_expr(); fac.append(f)
print('factors',fac,'degree',sp.Poly(Q,x,s).degree(x),sp.Poly(Q,x,s).degree(s))
def coeffs(E):
    p=sp.Poly(E,x,s);dx,ds=p.degree(x),p.degree(s)
    c=[[Fr(0)]*(ds+1) for _ in range(dx+1)]
    for (i,j),v in p.terms(): c[i][j]=Fr(int(v.p),int(v.q))
    return c
def bern1(a):
    n=len(a)-1
    return [sum(Fr(comb(i,j),comb(n,j))*a[j] for j in range(i+1)) for i in range(n+1)]
def tobern(c):
    c=[bern1(r) for r in c]; return [list(r) for r in zip(*[bern1(list(col)) for col in zip(*c)])]
def split1(a):
    L=[];R=[];a=list(a)
    while a:
        L.append(a[0]);R.append(a[-1]);a=[(u+v)/2 for u,v in zip(a,a[1:])]
    return L,R[::-1]
def certify(E,maxd=16):
    st=[(tobern(coeffs(E)),0,(0,1,0,1))];cnt=0
    while st:
        b,d,box=st.pop();cnt+=1
        if min(min(r) for r in b)>=0: continue
        if d>maxd or min(b[0][0],b[0][-1],b[-1][0],b[-1][-1])<0: return False,box,cnt
        x0,x1,s0,s1=box
        if d%2==0:
            z=[split1(c) for c in zip(*b)]
            A=[list(r) for r in zip(*[q[0] for q in z])];C=[list(r) for r in zip(*[q[1] for q in z])];m=(x0+x1)/2
            st+=[(A,d+1,(x0,m,s0,s1)),(C,d+1,(m,x1,s0,s1))]
        else:
            z=[split1(r) for r in b];m=(s0+s1)/2
            st+=[([q[0] for q in z],d+1,(x0,x1,s0,m)),([q[1] for q in z],d+1,(x0,x1,m,s1))]
    return True,None,cnt
if __name__=='__main__':
    print('P/factors >= 0:',certify(Q)); print('B >= 0:',certify(sp.expand(B)))
