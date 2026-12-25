# independent algebra: contributions of node pairs +-x as functions of u=x^2, trace over conjugates
import sympy as sp, mpmath as mp
from flint import nmod_poly
t,u,s,p,y,a,b=sp.symbols('t u s p y a b')
def pair(us,k,odd):
    # nodes +-sqrt(us[i]) (and 0): int (t^2+u)V^2/(2u V(sqrt u)^2), V=prod_{i!=k}(t^2-u_i)*(t if odd)
    v2=(t**2 if odd else 1); uk=us[k]; d=(uk if odd else 1)
    for i,q in enumerate(us):
        if i!=k: v2*=(t**2-q)**2; d*=(uk-q)**2
    P=sp.Poly(sp.expand((t**2+uk)*v2),t)
    return sum(2*c/sp.Integer(m+1) for (m,),c in P.terms())/(2*uk*d)
def zero(us):
    P=sp.Poly(sp.expand(sp.prod([(t**2-q)**2 for q in us])),t)
    return sum(2*c/sp.Integer(m+1) for (m,),c in P.terms())/sp.prod([q**2 for q in us])
print('n=2',pair([sp.Integer(1)],0,0),'n=3',[sp.factor(sp.cancel(pair([1],0,1)+zero([1])))])
# n=3 general
def full(xs):
    r=0
    for k,x in enumerate(xs):
        q=sp.prod([(t-z)/(x-z) for j,z in enumerate(xs) if j!=k]); r+=sp.integrate(sp.expand(sp.expand(sp.numer(sp.together(q)))**2),(t,-1,1))/sp.denom(sp.together(q))**2
    return sp.cancel(sp.together(r))
print('n=3 diff',sp.factor(full([-1,a,1])-sp.Rational(8,5)))
for n in (4,5):
    odd=n%2; us=[sp.Integer(1),u]
    f=sp.cancel(sp.together(pair(us,0,odd)+pair(us,1,odd)+(zero(us) if odd else 0)))
    N,D=sp.fraction(f); d=sp.factor(sp.numer(sp.together(sp.diff(f,u))));print(n,sp.factor(f),'| deriv',d)
    for h,_ in sp.factor_list(d)[1]:
        R=sp.factor_list(sp.resultant(h,sp.expand(y*D-N),u))
        rr=[r.evalf(20) for r in sp.Poly(h,u).real_roots()]
        print(h,rr,[f.subs(u,r).evalf(20) for r in rr if r not in(0,1)],'value poly',R,[ [q.evalf(15) for q in sp.Poly(g,y).real_roots()] for g,_ in R[1]])
# n=4 full two-variable
f=full([-1,a,b,1]); A=sp.numer(sp.cancel(sp.diff(f,a)));B=sp.numer(sp.cancel(sp.diff(f,b)))
A=sp.factor_list(A)[1];B=sp.factor_list(B)[1]
print('A',A,'\nB',B)
A=max((h for h,_ in A),key=lambda h:sp.Poly(h,a,b).total_degree());B=max((h for h,_ in B),key=lambda h:sp.Poly(h,a,b).total_degree())
for h,m in sp.factor_list(sp.resultant(A,B,a))[1]: print('res4',h,m,[r.evalf(12) for r in sp.Poly(h,b).real_roots()])
print('b=0',sp.factor(A.subs(b,0)),sp.factor(B.subs(b,0)),flush=True)
for n in (6,7):
    odd=n%2; U=[sp.Integer(1),u,s-u]
    red=lambda e: sp.rem(sp.Poly(sp.expand(e),u),sp.Poly(u**2-s*u+p,u))
    c1=sp.together(pair(U,1,odd)); nu,de=sp.fraction(c1)
    nu,de=red(nu),red(de)
    conj=lambda P: red(P.as_expr().subs(u,s-u))
    nn=red((nu*conj(de)).as_expr()+(conj(nu)*de).as_expr()); dd=red((de*conj(de)).as_expr())
    assert nn.degree()<=0 and dd.degree()<=0
    c0=sp.together(pair([1,a,b],0,odd)); 
    def symm(e):
        e=sp.expand(e); r=red(sp.expand(e.subs({a:u,b:s-u}))); assert r.degree()<=0; return r.as_expr()
    f=nn.as_expr()/dd.as_expr()+symm(sp.numer(c0))/symm(sp.denom(c0))
    if odd:
        z=sp.together(zero([1,a,b])); f+=symm(sp.numer(z))/symm(sp.denom(z))
    f=sp.cancel(sp.together(f)); N,D=sp.fraction(f); print('n',n,'D',sp.factor(D))
    Afl=sp.factor_list(sp.numer(sp.cancel(sp.diff(f,s))))[1]; Bfl=sp.factor_list(sp.numer(sp.cancel(sp.diff(f,p))))[1]
    print('factors A',Afl,'\nfactors B',Bfl)
    A=max((h for h,_ in Afl),key=lambda h:len(sp.Add.make_args(h)));B=max((h for h,_ in Bfl),key=lambda h:len(sp.Add.make_args(h)))
    print('lc_p A',sp.LC(A,p),'lc_p B',sp.LC(B,p))
    F=sp.lambdify((s,p),[A,B],'mpmath'); fv=sp.lambdify((s,p),f,'mpmath')
    mp.mp.dps=60; st={6:(.7485748,.2765187),7:(.8161267,.4568661)}[n]
    r=mp.findroot(lambda x,z:F(x,z),(st[0]**2+st[1]**2,(st[0]*st[1])**2)); print('s,p',r.T,'value',mp.nstr(fv(*r),40))
    G=None
    for h,m in sp.factor_list(sp.resultant(A,B,p))[1]:
        P=sp.Poly(h,s); print('deg',P.degree(),'mult',m,[str(q.evalf(15)) for q in P.real_roots()])
        if abs(P.eval(sp.Float(str(r[0]),60)))/max(map(abs,P.all_coeffs()))<1e-40: G=P; assert m==1
    print('G',G.as_expr())
    co=[int(z) for z in G.all_coeffs()][::-1]; seen={}
    for q in sp.primerange(5,1500):
        if co[-1]%q==0: continue
        fa=nmod_poly([z%q for z in co],q).factor()[1]
        if all(m==1 for _,m in fa): seen.setdefault(tuple(sorted(g.degree() for g,_ in fa)),q)
    d=G.degree(); print('irred',seen.get((d,)),[(k,q) for k,q in seen.items() if k[-1]>d//2 and sp.isprime(k[-1]) and k[-1]<=d-3 and all(j%k[-1] for j in k[:-1])][:8])
    # value at all real conjugates with p from gcd (common root)
    for q in G.real_roots():
        x=mp.mpf(str(q.evalf(60))); ca=[mp.mpf(str(c)) for c in sp.Poly(A.subs(s,sp.Float(str(x),60)),p).all_coeffs()]
        for z in mp.polyroots(ca,maxsteps=1000,extraprec=400):
            if abs(F(x,z)[1])<1e-30: print('conj',mp.nstr(x,16),mp.nstr(z,16),'I',mp.nstr(fv(x,z),18))
