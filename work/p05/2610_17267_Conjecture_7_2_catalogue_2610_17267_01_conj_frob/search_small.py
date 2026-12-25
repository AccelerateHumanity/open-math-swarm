# fixed small a: choose m, v<a, primes p_k | y_k = v+(m-1-k)a, consistent classes; minimize L = prod primes
import itertools
from math import prod
from sympy import primefactors
def best(a):
    res=None
    for m in range(4,9):
        for v in range(a):
            if m==4 and v < a-4: continue
            ys=[v+(m-1-k)*a for k in range(m)]
            opts=[ (primefactors(y) if y>0 else [2,3,5,7,11,13]) for y in ys]
            for ps in itertools.product(*opts):
                cls={};ok=True
                for k,p in enumerate(ps):
                    if p in cls and (k-cls[p])%p: ok=False;break
                    cls.setdefault(p,k)
                if not ok: continue
                L=prod(cls)
                if res is None or L<res[0]:
                    res=(L,m,v,ps)
    return res
for a in range(3,15): print(a,best(a))
