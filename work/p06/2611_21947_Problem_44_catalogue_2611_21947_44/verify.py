# Exact check (rational arithmetic) of the example C = conv(0,e_i,(1,..,1)), D = conv(0,e_i).
from fractions import Fraction as F
import random
random.seed(1)
def rnd(m):
    w=[F(random.randint(0,20)) for _ in range(m)]
    s=sum(w)
    return [x/s for x in w] if s else rnd(m)
for n in range(2,7):
    V=[[F(0)]*n]+[[F(int(i==j)) for i in range(n)] for j in range(n)]
    VC=V+[[F(1)]*n]
    for g in (F(1),F(10),F(1000)):
        lam=n*(1+g)/(1+n*g)
        for _ in range(200):
            c=rnd(n+2); x=[sum(c[k]*VC[k][i] for k in range(n+2)) for i in range(n)]
            y=[(1+g)*t/(1+g*sum(x)) for t in x]
            assert min(y)>=0 and sum(y)<=lam                      # Psi(C) in lam*D
            c=rnd(n+1); y=[sum(c[k]*V[k][i] for k in range(n+1)) for i in range(n)]
            x=[t/(1+g-g*sum(y)) for t in y]
            assert min(x)>=0 and sum(x)<=1                         # preimage in D, hence in C
            assert [(1+g)*t/(1+g*sum(x)) for t in x]==y            # D in Psi(C)
        print(n,g,"ratio",lam,float(lam))
