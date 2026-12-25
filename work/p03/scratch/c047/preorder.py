# tests Conj 7.2 (double Ehrhart), 4.2 (matrix duality), 8.2 (M-duality) of 2605.26916 on all preorders n<=4
import itertools, sympy as sp, random
from math import comb
from functools import lru_cache
def preorders(n):
    pairs=[(i,j) for i in range(n) for j in range(n) if i!=j]
    seen=set()
    for bits in range(1<<len(pairs)):
        R={(i,i) for i in range(n)}|{p for k,p in enumerate(pairs) if bits>>k&1}
        if all((a,d) in R for (a,b) in R for (c,d) in R if b==c):
            key=min(tuple(sorted((p[a],p[b]) for a,b in R)) for p in itertools.permutations(range(n)))
            if key not in seen: seen.add(key); yield R
def ideals(n,R):
    return [I for I in range(1,1<<n) if all(I>>a&1 for (a,b) in R if I>>b&1)]
def pts(n,Is,r,s):
    out=[]
    for x in itertools.product(range(r*n+s+1),repeat=n):
        if all(sum(x[i] for i in range(n) if I>>i&1)<=r*bin(I).count('1')+s for I in Is): out.append(x)
    return out
x,y=sp.symbols('x y')
def gb(t,a): # binom(t+a-1,a) for any integer t
    r=1
    for i in range(a): r=r*(t+i)
    f=1
    for i in range(1,a+1): f*=i
    assert r%f==0
    return r//f
for n in (1,2,3,4):
    c=0
    for R in preorders(n):
        Rd={(b,a) for a,b in R}
        P=pts(n,ideals(n,Rd),1,0)
        def E(r,s):
            return sum(gb(s+1,n-sum(a))*sp.prod([gb(r,e) for e in a]) for a in P)
        assert E(1,1)==len(pts(n,ideals(n,R),1,1)); assert E(2,0)==len(pts(n,ideals(n,R),2,0))
        for u in range(-3,5):
            for v in range(-3,5): assert E(-u,-v)==(-1)**n*E(u-1,v-1)
        P=pts(n,ideals(n,R),1,0)
        Mb=lambda X,Y: sp.expand(sum((1-Y)**(sum(b)-sum(t>0 for t in b))*(Y*(X-1))**sum(t>0 for t in b) for b in P))
        # check formula for transmuted M directly at a point
        def M(X,Y):
            S=0
            for b in P:
                for e in itertools.product((0,1),repeat=n):
                    if all(bi>=ei for bi,ei in zip(b,e)): S+=(-1)**sum(e)*X**(sum(b)-sum(e))*Y**sum(b)
            return S
        X0,Y0=sp.Rational(2,7),sp.Rational(3,5)
        assert M((1-Y0)/(1-X0*Y0),1-X0*Y0)==Mb(X0,Y0)
        assert sp.expand((x*y)**n*Mb(1/x,1/y)-Mb(y,x))==0
        c+=1
    print(n,c,"preorders ok",flush=True)
