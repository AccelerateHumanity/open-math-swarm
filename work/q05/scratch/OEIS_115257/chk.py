from sympy import Poly, symbols, binomial, Rational, factor_list
import sys
x=symbols('x')
N=int(sys.argv[1])
bad=[]
for n in range(1,N+1):
    P=Poly([binomial(2*k,k)**2 for k in range(n,-1,-1)],x)
    Q=Poly([Rational(binomial(2*k,k)**2,k+1) for k in range(n,-1,-1)],x)
    for nm,F in (('P',P),('Q',Q)):
        c,fl=F.factor_list()
        if len(fl)!=1 or fl[0][1]!=1: bad.append((n,nm)); print("BAD",n,nm,flush=True)
print("done",N,bad)
