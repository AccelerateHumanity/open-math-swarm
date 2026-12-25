import sympy as sp
u,v,z,L=sp.symbols('u v z L')
T=sp.exp(L)
I=sp.exp(L*(u-v)/2)*(v-u-z)*(1/u+1/(v-z)-L/2)*(1/(u+z)+1/v+L/2)/(z*u*v)
Ru=sum(sp.residue(I,u,p) for p in (0,-z))
M=sum(sp.residue(sp.simplify(Ru),v,p) for p in (0,z))
M=sp.simplify(sp.expand(M))
print(M)
f=sp.lambdify((z,L),M,'mpmath')
import mpmath as mp
for Tv in [1e6,1e12,1e24]:
    Lv=mp.log(Tv); zz=1.5/Lv+1j
    a=f(zz,Lv); b=f(zz,Lv+mp.log(2))
    print(Tv,a,b,abs(b-a))
