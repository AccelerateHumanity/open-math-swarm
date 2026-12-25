"""Check of the key identity behind arXiv:2610.20146 Conj 3.2 (real reflection groups, eps(s)=-1).
D_xi = h*xi + c*sum_s xi(a_s)/a_s * s  (xi a vector field on V).  Claim:
[D_xi,D_eta] = h*D_[xi,eta] + c*sum_s D_{z_s} s,
z_s = (xi(a_s)/a_s)(s.eta-eta) - (eta(a_s)/a_s)(s.xi-xi).
and z_s is regular and tangent to the irreducible flats of rank>=2 when xi, eta are.
Exact test on random polynomials, groups S3 on C^3 and S4 on C^4 (permutation action), B2 on C^2."""
import sympy as sp, random
from itertools import combinations
random.seed(1)
h,c=sp.Rational(3),sp.Rational(5)
def run(name,n,refl,fields,ideals):
    x=sp.symbols('x0:%d'%n)
    # refl: (alpha, images) ; s acts on functions by substitution (involution)
    def act(s,f): return sp.sympify(f).subs(dict(zip(x,s[1])),simultaneous=True)
    def ap(xi,f): return sum(a*sp.diff(f,v) for a,v in zip(xi,x))
    def D(xi,f): return h*ap(xi,f)+c*sum(ap(xi,s[0])/s[0]*act(s,f) for s in refl)
    def conj(s,xi): return [sp.expand(act(s,ap(xi,act(s,v)))) for v in x]
    ok=True
    for xi,eta in combinations(fields(x),2):
        f=sum(random.randint(-3,3)*sp.prod(random.choices(x,k=2)) for _ in range(3))+x[0]
        br=[ap(xi,b)-ap(eta,a) for a,b in zip(xi,eta)]
        rhs=h*D(br,f)
        for s in refl:
            z=[sp.cancel((ap(xi,s[0])*(p-q)-ap(eta,s[0])*(u-w))/s[0]) for p,q,u,w in zip(conj(s,eta),eta,conj(s,xi),xi)]
            assert all(sp.denom(t).is_number for t in z),'pole'
            for flat in ideals(x):   # flat given by linear forms: z must preserve ideal
                sol=sp.solve(flat,dict=True)[0]
                assert all(sp.expand(ap(z,l).subs(sol))==0 for l in flat),'not tangent'
            rhs+=c*D(z,act(s,f))
        d=D(xi,D(eta,f))-D(eta,D(xi,f))-rhs
        ok&=sp.cancel(sp.together(d))==0
    print(name,ok,flush=True)
def Sn(n):
    x=sp.symbols('x0:%d'%n); R=[]
    for i,j in combinations(range(n),2):
        im=list(x); im[i],im[j]=im[j],im[i]; R.append((x[i]-x[j],im))
    return R
r=lambda x:random.randint(-3,3)
def f3(x):
    # tangent to line x0=x1=x2: arbitrary (field constant along diag) + ideal combos
    I=[x[0]-x[1],x[1]-x[2]]
    return [[sp.expand(sum(I[k]*(r(x)+r(x)*x[m]) for k in(0,1) for m in(0,)) + x[2]) for _ in x] for _ in range(3)]
run('S3',3,Sn(3),f3,lambda x:[[x[0]-x[1],x[1]-x[2]]])
def f4(x):
    # p(x_i)+ symmetric-type fields, tangent to every flat x_i=x_j=x_k, plus one vanishing on all triple flats
    v=(x[0]-x[1])*(x[2]-x[3])  # vanishes on every triple-equal flat
    return [[a**2 for a in x],[a**3+x[0]*x[1]*x[2]*x[3] for a in x],[v,0,0,v],[0,v*x[1],0,v]]
run('S4',4,Sn(4),f4,lambda x:[[x[i]-x[j],x[j]-x[k]] for i,j,k in combinations(range(4),3)])
x=sp.symbols('x0:2')
B2=[(x[0],[-x[0],x[1]]),(x[1],[x[0],-x[1]]),(x[0]-x[1],[x[1],x[0]]),(x[0]+x[1],[-x[1],-x[0]])]
run('B2',2,B2,lambda x:[[r(x)*x[0]+r(x)*x[1]+x[0]*x[1],r(x)*x[0]+x[1]**2] for _ in range(4)],lambda x:[[x[0],x[1]]])
