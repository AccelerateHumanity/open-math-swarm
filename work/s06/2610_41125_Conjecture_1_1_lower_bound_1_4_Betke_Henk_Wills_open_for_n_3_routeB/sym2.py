import sympy as sp
N,th,c,b,k,a=sp.symbols('N theta c b k a',nonnegative=True)
# n=2: a=P/Q>=1, Q=N+theta+1/a
Q=N+th+1/a; P=a*Q
S2=a*sp.summation(th+k,(k,0,N-1)); T2=(P-1)*(Q-2)/2
print("n=2: a*(S-T) =",sp.factor(sp.expand((S2-T2)*a)))
# n=3
al=1/c; be=al+b; r=N+th+2*c; q=al*r; p=be*r; ga=2*be/al-1
S=sp.summation(al*(th+k)*(be*(th+k)+ga)/2,(k,0,N-1)); T=(p-1)*(q-2)*(r-3)/6
D=sp.expand((S-T)*c)   # = A0 + b*A1
A0=D.subs(b,0); A1=sp.expand((D-A0)/b)
cA0=sp.expand(c*A0)
claim=N**2*(1-c)/4+N*(1-c)*(1+4*c)/12+N*th*(1-c)/2-c**2*th/3-c*th**2/2+c*th/2+th**2/2-th**3/6
print("cA0 check:",sp.simplify(cA0-claim))
# lower bound using N>=1: cA0 - [(1-c)(1/4+th/2+th^2/2)+c th/6 - th^3/6] should be >=0 for N>=1
L=(1-c)*(sp.Rational(1,4)+th/2+th**2/2)+c*th/6-th**3/6
rest=sp.factor(sp.expand(cA0-L))
print("cA0 - L =",rest)
A1_1=sp.expand(A1.subs(N,1)); print("A1(1) =",sp.collect(A1_1,th))
dA1=sp.expand(sp.diff(A1,N).subs(N,1)); print("dA1/dN at 1 =",dA1, " A1 leading coeff:",sp.Poly(A1,N).coeffs()[0])
