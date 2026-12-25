import itertools, sympy
from sympy import cyclotomic_poly, Poly, symbols, primerange
x=symbols('x')
import numpy as np
cache={}
def phi(n):
    if n not in cache: cache[n]=np.array(Poly(cyclotomic_poly(n,x),x).all_coeffs()[::-1],dtype=object)
    return cache[n]
def prod(fs):
    r=np.array([1],dtype=object)
    for f,e in fs:
        for _ in range(e): r=np.convolve(r,phi(f))
    return r
V=list(itertools.product(range(3),repeat=4))
cor=[v for v in V if v[0]+v[1]+v[2]>4+v[3] or (6-v[0]-v[1]-v[2])>2+(2-v[3])]
print(len(cor), (2,2,1,1) in cor)
table=[(2,0,0,0),(2,1,0,1),(2,0,1,1),(2,1,1,1),(2,1,1,2),(2,2,0,2),(2,2,1,2),(2,1,1,2),(2,0,2,2),(2,1,2,2),(2,2,2,2),(1,1,1,1)]
rest=[v for v in V if v not in cor and v not in table]
print(len(set(table)),len(rest))
import sys
P=list(primerange(2,int(sys.argv[1])))
res={}
for p,q,r in itertools.permutations(P,3):
    if p>q or p*q*r>int(sys.argv[2]): continue
    for v in rest+list(set(table)):
        a,b,c,d=v
        A=prod([(p,2),(q,2),(p*q,a),(p*r,b),(q*r,c),(p*q*r,d)])
        B=prod([(r,2),(p*q,2-a),(p*r,2-b),(q*r,2-c),(p*q*r,2-d)])
        if min(A)>=0 and min(B)>=0: res.setdefault(v,[]).append((p,q,r))
for v in res: print(v, v in table, len(res[v]), res[v][:12] if v not in table or v==(1,1,1,1) else '')
