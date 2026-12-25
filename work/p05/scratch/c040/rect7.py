import sympy as sp, itertools, math
p,q,P,Q=sp.symbols('p q P Q')
W=[7*(8*q+p),7*(7*q-p),7*(7*q+p),7*(8*q-p),63*q,7*(p-q),7*(p+q)]
H=[5*(8*Q-P),sp.Rational(15,2)*(7*Q+P),sp.Rational(15,2)*(7*Q-P),5*(8*Q+P),25*Q,sp.Rational(25,2)*(P+Q),sp.Rational(25,2)*(P-Q)]
A=[sp.expand(w*h) for w,h in zip(W,H)]
for a in A: print(a)
# search: x-direction (p,q) and y-direction (P,Q) independent, q<p<7q, same parity; n=105q, m=105Q
def sols(maxq):
    out=[]
    for qq in range(1,maxq):
        pp=round(qq*math.sqrt(19))
        for p0 in (pp-1,pp,pp+1,pp-2,pp+2):
            if (p0-qq)%2==0 and qq<p0<7*qq: out.append((p0,qq))
    return out
S=sols(400000)
f=[sp.lambdify((p,q,P,Q),a) for a in A]
import collections
best=[]
# for defect bounded need both p/q and P/Q very close to sqrt19: restrict to |p^2-19q^2| small
Sx=[(a,b) for a,b in S if abs(a*a-19*b*b)<=40]
print(len(Sx))
for (a,b) in Sx:
  for (c,d) in Sx:
    if b<50 or d<50: continue
    ar=[g(a,b,c,d) for g in f]
    dims=[tuple(sorted((w.subs({p:a,q:b}),h.subs({P:c,Q:d})))) for w,h in zip(W,H)] if False else None
    D=max(ar)-min(ar)
    best.append((D,a,b,c,d))
best.sort(); print(best[:20])
