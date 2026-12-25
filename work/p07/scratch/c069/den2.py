# den(n)=prod_{e<=n}(1+x^e)^{floor(log2(n/e))+1}
import sympy as sp
x=sp.symbols('x')
for n in range(1,15):
    A=sp.prod([sp.cyclotomic_poly(2*e,x)**(n//e) for e in range(1,n+1)]); B=sp.prod([(1+x**e)**((n//e).bit_length()) for e in range(1,n+1)])
    assert sp.expand(A-B)==0
print("identity ok")
