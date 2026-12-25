# checks the explicit upper-bound certificate  ab + h^2 = a s(b)+s(a)e(b)+(e(a)+e(b))^2/2+sum(h-e)(h+e)/2
import sympy as sp
a,b,v=sp.symbols('a b v')
for M in range(1,6):
    x=1-2*v; T=sp.chebyshevt(M,x); U=sp.chebyshevu(M-1,x); h=sp.Rational(1,4*M*M)
    e=sp.expand(v*(1-v)*U**2/M**2); s=sp.expand(v-e)
    assert sp.expand(h-e-T**2/(4*M*M))==0
    E=lambda w:e.subs(v,w); S=lambda w:s.subs(v,w)
    assert sp.expand(a*b+h**2-(a*S(b)+S(a)*E(b)+(E(a)+E(b))**2/2+((h-E(a))*(h+E(a))+(h-E(b))*(h+E(b)))/2))==0
    # s >= 0 on R: positive at sample points between its real roots
    rr=sorted(set(sp.real_roots(sp.Poly(s,v)))); pts=[rr[0]-1]+[(p+q)/2 for p,q in zip(rr,rr[1:])]+[rr[-1]+1] if s!=0 else []
    assert all(sp.N(s.subs(v,p),30)>0 for p in pts); print(M,"ok",len(rr))
