# all linear relations among operator words of length <=n, statewise, for A and B separately and jointly
from trans import *
from sympy import Matrix
import sys
n=int(sys.argv[1]); dep=int(sys.argv[2])
W=[''.join(w) for l in range(n+1) for w in product('MDU',repeat=l)]
def states(st):
    lev={()};a={()}
    for i in range(dep):
        lev={x for s in lev for t in 'MDU' for x in st(s,t)}-{'E'}; a|=lev
    return a
def rows(st,nm):
    r={}
    for s in states(st):
        for j,w in enumerate(W):
            for x,k in run(st,w,Counter({s:1})).items(): r.setdefault((nm,s,x),{})[j]=k
    return {tuple(sorted(v.items())) for v in r.values()}
from fractions import Fraction as F
def null(rs):
    piv={}
    order=lambda j:-j
    for r in rs:
        v={j:F(k) for j,k in r}
        for p in sorted(v): pass
        while v:
            p=min(v)
            if p in piv:
                c=v[p]
                for j,k in piv[p].items():
                    v[j]=v.get(j,0)-c*k
                    if v[j]==0: del v[j]
            else:
                c=v[p]; piv[p]={j:k/c for j,k in v.items()}; break
    # back-substitute: kernel basis with free columns
    free=[j for j in range(len(W)) if j not in piv]
    out=[]
    for f in free:
        x={f:F(1)}
        for p in sorted(piv,reverse=True):
            t=-sum(k*x.get(j,0) for j,k in piv[p].items() if j!=p)
            if t: x[p]=t
        out.append(x)
    return out
def show(x): return ' '.join(f'{"+" if c>0 else "-"}{abs(c) if abs(c)!=1 else ""}[{W[j]}]' for j,c in sorted(x.items(),reverse=True))
a=rows(stepA,'A');b=rows(stepB,'B')
for nm,r in(('A',a),('B',b),('AB',a|b)):
    k=null(r); print(nm,len(k),'relations')
    if nm=='AB' or len(k)<12:
        for x in k: print('  ',show(x))
