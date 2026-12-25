# (1) exact phi_P of Examples 5.6/5.7 from direct lattice-point counts (counts*.txt from count.cpp, k=0..21):
#     identity part: h* = (1-t)^7 Ehr truncated (deg<=6, higher coefficients must vanish up to 21);
#     sigma part: H = (1-t^2)^p * sum N(k) t^k (deg <= 2p-1 by Stanley; coefficients 2p..21 must vanish), phi(sigma)=H/(1+t)^(p-q).
# (2) lemma: (t - t^2 + t^3)(1+...+t^(m-1)) has nonnegative coefficients for 2<=m<=200.
# (3) phi_{mP} for odd m up to 41 via the section formula, all effective for m>=3.
import sympy as sp
t=sp.symbols('t')
def load(f): return [tuple(map(int,l.split()))[1:] for l in open(f)]
for nm,p,q in (('5.6',4,3),('5.7',5,2)):
    s=load('counts%s.txt'%nm); K=len(s)-1
    h=sp.Poly(sp.expand(sum(s[k][0]*t**k for k in range(K+1))*(1-t)**7),t).all_coeffs()[::-1]
    assert all(c==0 for c in h[7:K+1]); h=sp.Poly(sum(h[i]*t**i for i in range(7)),t)
    H=sp.Poly(sp.expand(sum(s[k][1]*t**k for k in range(K+1))*(1-t**2)**p),t).all_coeffs()[::-1]
    assert all(c==0 for c in H[2*p:K+1]); H=sp.Poly(sum(H[i]*t**i for i in range(2*p)),t)
    g,r=sp.div(H,sp.Poly((1+t)**(p-q),t)); assert r.is_zero
    c0=sp.expand((h.as_expr()+g.as_expr())/2); c1=sp.expand((h.as_expr()-g.as_expr())/2)
    print(nm,'h*=',h.as_expr(),' H=',H.as_expr(),' phi = (',c0,')chi0 + (',c1,')chi1')
    for m in range(3,42,2):
        J=sum(t**j for j in range(m)); Ev=sum(t**j for j in range(0,m,2)); Od=sum(t**j for j in range(1,m,2))
        X=sp.expand(Ev**q if q==0 else sum(sp.binomial(q,j)*Ev**(q-j)*Od**j for j in range(0,q+1,2)))
        Y=sp.expand(sum(sp.binomial(q,j)*Ev**(q-j)*Od**j for j in range(1,q+1,2)))
        A0=sp.Poly(sp.expand((c0*X+c1*Y)*J**p),t).all_coeffs()[::-1]; A1=sp.Poly(sp.expand((c0*Y+c1*X)*J**p),t).all_coeffs()[::-1]
        a0=A0[::m]; a1=A1[::m]
        assert all(x>=0 for x in a0+a1), (m,a0,a1)
        if m<=7: print('  m=%d'%m,list(zip(a0,a1)))
    print('  phi_{mP} effective for all odd 3<=m<=41')
for m in range(2,201):
    c=sp.Poly(sp.expand((t-t**2+t**3)*sum(t**j for j in range(m))),t).all_coeffs()
    assert min(c)>=0
print('lemma (t-t^2+t^3)J_m >= 0 checked for 2<=m<=200')
