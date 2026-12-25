# Checks that products of R_{0^(k-1)} form a Z-basis of NSym_n, using only R_s R_t = R_{s0t} + R_{s1t}.
from itertools import product
from sympy import Matrix
def comps(n):
    if n==0: yield (); return
    for k in range(1,n+1):
        for c in comps(n-k): yield (k,)+c
def mul(a,s):
    r={}
    for t,c in a.items():
        for z in '01': r[t+z+s]=r.get(t+z+s,0)+c
    return r
for n in range(1,7):
    idx={''.join(w):i for i,w in enumerate(product('01',repeat=n-1))}
    rows=[]
    for c in comps(n):
        a={'0'*(c[0]-1):1}
        for k in c[1:]: a=mul(a,'0'*(k-1))
        row=[0]*len(idx)
        for s,v in a.items(): row[idx[s]]=v
        rows.append(row)
    d=Matrix(rows).det(); print(n,len(rows),d); assert abs(d)==1
