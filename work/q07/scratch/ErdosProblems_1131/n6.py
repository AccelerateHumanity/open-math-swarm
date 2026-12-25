from sympy import *
from sympy.polys.polyfuncs import symmetrize
import sys
t,a,b,s,p,y=symbols('t a b s p y')
odd=len(sys.argv)>1
xs=[-1,-a,-b,b,a,1]+([0] if odd else [])
W=expand((t**2-1)*(t**2-a**2)*(t**2-b**2)*(t if odd else 1))
S=0
for k in xs:
    q=cancel(W/(t-k)); S+=integrate(expand(q**2),(t,-1,1))/q.subs(t,k)**2
f=cancel(together(S)); N,Dn=fraction(f)
def sym(g):
    P=Poly(g,a,b); assert all(i%2==0 and j%2==0 for i,j in P.monoms())
    g=sum(c*a**(i//2)*b**(j//2) for (i,j),c in P.terms())
    r=symmetrize(g,[a,b],formal=True); assert r[1]==0
    return expand(r[0].subs({r[2][0][0]:s,r[2][1][0]:p}))
N,Dn=sym(N),sym(Dn); print('f=',N,'/',factor(Dn))
bad=[p,s-p-1,p-s+1,s**2-4*p,1-s+p]
def core(g):
    r=1
    for h,m in factor_list(g)[1]:
        if any(expand(h-c)==0 or expand(h+c)==0 for c in bad): continue
        r*=h
    return expand(r)
A=core(diff(N,s)*Dn-N*diff(Dn,s)); B=core(diff(N,p)*Dn-N*diff(Dn,p))
print('A',A,'\nB',B,flush=True)
u0,v0=(0.8161267**2,0.4568661**2) if odd else (0.7485748**2,0.2765187**2)
R=resultant(A,B,p)
G=None
for h,m in factor_list(R)[1]:
    P=Poly(h,s); rr=[r.evalf(15) for r in P.real_roots()]; print('deg',P.degree(),'mult',m,rr[:12])
    if any(abs(r-(u0+v0))<1e-5 for r in rr): G=P
print('minpoly of s:',G)
from flint import nmod_poly
def cyc(P):
    seen={}; co=[int(z) for z in P.all_coeffs()][::-1]
    for pr in primerange(5,1100):
        if co[-1]%pr==0: continue
        F=nmod_poly([z%pr for z in co],pr).factor()[1]
        if all(m==1 for _,m in F): seen.setdefault(tuple(sorted(g.degree() for g,_ in F)),pr)
    return seen
Z=cyc(G); d=G.degree(); print('irred',Z.get((d,)),'big prime cycle',[(k,q) for k,q in Z.items() if (k[-1],d) in ((17,20),(23,27))][:4],'(1,d-1)',Z.get((1,d-1)))
# value: high precision, then minimal polynomial by lattice reduction
import mpmath as mp
mp.mp.dps=400
F=lambdify((s,p),[A,B],'mpmath'); r=mp.findroot(lambda x,z:F(x,z),(mp.mpf(u0+v0),mp.mpf(u0*v0)),tol=mp.mpf(10)**-380)
val=lambdify((s,p),N/Dn,'mpmath')(r[0],r[1]); print('value',mp.nstr(val,40))

fval=lambdify((s,p),N/Dn,'mpmath')
for r0 in [q for q in G.real_roots()]:
    x=mp.mpf(str(r0.evalf(60))); mp.mp.dps=50
    co=[mp.mpf(str(z)) for z in Poly(A.subs(s,Float(str(x),50)),p).all_coeffs()]
    for z in mp.polyroots(co,maxsteps=500,extraprec=300):
        bz=abs(lambdify((s,p),B,'mpmath')(x,z))
        if bz<1e-25: print('real s',mp.nstr(x,15),'p',mp.nstr(z,15),'I',mp.nstr(fval(x,z),20))
