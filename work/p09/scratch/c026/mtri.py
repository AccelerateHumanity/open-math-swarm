# 2605.26916 Conj 8.2 (M-triangle) and 4.9 (q-zeta at [-1]) on all preorders n<=4
import itertools,sympy as sp
import importlib.util,sys,io,contextlib
src=open('preorders.py').read().split("from scipy")[0];exec(src)
x,y,q=sp.symbols('x y q')
b1=b2=0
from collections import Counter
for n in range(1,5):
    seen=set()
    for r in preorders(n):
        Is=ideals(r);N=Counter();mx=Counter();z=Counter()
        for a in itertools.product(range(n+1),repeat=n):
            if sum(a)<=n and all(sum(a[e] for e in range(n) if I>>e&1)<=bin(I).count('1') for I in Is):
                s=sum(1 for c in a if c);N[sum(a)-s,s]+=1
                if sum(a)==n:mx[s]+=1
                if max(a)<=2:z[a.count(1),a.count(2)]+=1
        k=(tuple(sorted(N.items())),tuple(sorted(z.items())))
        if k in seen:continue
        seen.add(k)
        M=lambda X,Y:sum(c*(1-Y)**j*(Y*(X-1))**s for (j,s),c in N.items())
        if sp.expand(sp.expand((x*y)**n*M(1/x,1/y))-sp.expand(M(y,x)))!=0:b1+=1
        L=sum(c*(-1)**i*(1+1/q)**i*q**(-j) for (i,j),c in z.items());Rr=(-1)**n*sum(c*q**(-s) for s,c in mx.items())
        if sp.expand(L-Rr)!=0:b2+=1
    print(n,len(seen),'M-triangle failures',b1,'q-zeta failures',b2,flush=True)
