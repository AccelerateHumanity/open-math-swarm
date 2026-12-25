import sympy as sp, random
r,c,m,p,s,N=sp.symbols('r c m p s N',positive=True)
th=s+2; al=th/(p-m); a=al*m; kap=a*(N-2-a); A=kap**(1/(p-m))
B=A*(c+r**th)**(-1/(p-m))
V=B**m
lap=sp.diff(V,r,2)+(N-1)/r*sp.diff(V,r)
lhs=lap+r**s*B**p
rhs=-c*a*(a+th)*A**m*r**s*(c+r**th)**(-m/(p-m)-2)
# numeric check at random admissible points (high precision)
random.seed(11); worst=0
for i in range(400):
    N_=random.randint(3,15); s_=random.uniform(-1.99,-0.01); m_=random.uniform(1.001,6)
    pc=m_*(s_+N_)/(N_-2); p_=pc*(1+random.uniform(1e-3,3)); c_=random.uniform(1e-3,10); r_=10**random.uniform(-3,3)
    sub={N:N_,s:sp.Rational(s_),m:sp.Rational(m_),p:sp.Rational(p_),c:sp.Rational(c_),r:sp.Rational(r_)}
    L=sp.N(lhs.subs(sub),50); R=sp.N(rhs.subs(sub),50)
    assert R<0
    worst=max(worst,abs(L/R-1))
print("max rel err",worst)
