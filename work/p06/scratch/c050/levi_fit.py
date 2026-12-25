import sympy as sp
R=[l.split() for l in open('/home/user/open-math-swarm/work/p06/scratch/c050/levi.out') if l[0].isdigit()]
a=[int(r[2]) for r in R]; b=[int(r[3]) for r in R]
def fit(s0):
    for d in range(1,9):
      for sh in range(0,6):
        s=s0[sh:]
        if len(s)<2*d+1: continue
        M=sp.Matrix([[s[i+j] for j in range(d)] for i in range(len(s)-d)]); v=sp.Matrix([s[i+d] for i in range(len(s)-d)])
        if M[:d,:].det()==0: continue
        x=M[:d,:].LUsolve(v[:d,:])
        if M*x==v: return sh,d,list(x),'checks',len(s)-2*d
print(fit(a),fit(b))
for i in range(6,len(a)): print(i+1,a[i]/a[i-1],b[i]/a[i]-b[i-1]/a[i-1])
x,t=sp.symbols('x t')
_,d,c,_,_=fit(a)
D=sp.expand(1-sum(c[i]*x**(d-i) for i in range(d)))
A=sum(v*x**(i+1) for i,v in enumerate(a)); B=sum(v*x**(i+1) for i,v in enumerate(b))
tr=lambda p:sum(sp.Poly(p,x).coeff_monomial(x**i)*x**i for i in range(19))
P=tr(sp.expand(A*D)); Q=tr(sp.expand(B*D**2)); print('D',sp.factor(D),'\nA*D',P,'\nB*D^2',Q)
r0=min((r for r in sp.Poly(D,x).nroots(40) if abs(sp.im(r))<1e-20),key=abs); print('growth',1/r0)
# A~P/(D'(r)(z-r)), B~Q/(D'^2 (z-r)^2): B_n/A_n ~ n * (-1/r)*Q/(P D')
rho=-Q.subs(x,r0)/(P.subs(x,r0)*sp.diff(D,x).subs(x,r0))/r0
print('rho',sp.N(rho,30),'c=2-2rho',sp.N(2-2*rho,30))
g=sp.symbols('g'); F=sp.factor(D); fac=[f for f,_ in sp.factor_list(D)[1] if abs(f.subs(x,r0))<1e-20][0]
print('minpoly rho',sp.factor(sp.resultant(fac,sp.expand(g*x*P*sp.diff(D,x)+Q),x)))
