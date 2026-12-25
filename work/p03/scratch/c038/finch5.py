import sympy as sp
from math import lcm
x=sp.symbols('x')
def polyorder(f,d):
    # f irreducible over GF(2) of degree d: order divides 2^d-1
    n=2**d-1
    P=sp.Poly(f,x,modulus=2)
    o=n
    for q in sp.factorint(n):
        while o%q==0 and sp.Poly(x,x,modulus=2).__pow__(1) is not None:
            e=o//q
            r=sp.Poly(sp.rem(sp.Poly(x**1,x,modulus=2)**0,P),x,modulus=2)
            # compute x^e mod P
            r=pow_mod(e,P)
            if r==sp.Poly(1,x,modulus=2): o=e
            else: break
    return o
def pow_mod(e,P):
    res=sp.Poly(1,x,modulus=2); b=sp.Poly(x,x,modulus=2)
    while e:
        if e&1: res=(res*b).rem(P)
        b=(b*b).rem(P); e>>=1
    return res
for j in range(2,41):
    fl=sp.factor_list(x**j+x+1,modulus=2)[1]
    M=1
    for f,m in fl:
        d=sp.degree(f,x); M=lcm(M,polyorder(f,d))
    print(j,M,[sp.degree(f,x) for f,m in fl],flush=True)
