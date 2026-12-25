from trans import *
from closure import close
from sympy import Matrix, Rational
import sys
N=7
_,names=close([stepA,stepB],N)
def vec(w):
    d={}
    for i,st in enumerate((stepA,stepB)):
        for x,m in run(st,w).items(): d[(i,x)]=m
    return d
from fractions import Fraction as Fr
class Lin:
    def __init__(s): s.rows=[]
    def red(s,v,c):
        v=dict(v);c=dict(c)
        for piv,b,bc in s.rows:
            k=v.get(piv,0)
            if k:
                for x,m in b.items():
                    v[x]=v.get(x,0)-k*m
                    if v[x]==0: del v[x]
                for x,m in bc.items():
                    c[x]=c.get(x,0)-k*m
                    if c[x]==0: del c[x]
        return v,c
    def add(s,w,v):
        r,c=s.red({k:Fr(x) for k,x in v.items()},{w:Fr(1)})
        assert r
        piv=next(iter(r)); i=1/r[piv]
        s.rows.append((piv,{x:m*i for x,m in r.items()},{x:m*i for x,m in c.items()}))
    def expr(s,v):
        r,c=s.red({k:Fr(x) for k,x in v.items()},{})
        assert not r
        return {k:-x for k,x in c.items()}
L=Lin()
for w in names: L.add(w,vec(w))
def show(w):
    e=L.expr(vec(w)); return ' '.join(f'{"+" if c>0 else "-"}{abs(c) if abs(c)!=1 else ""}[{k}]' for k,c in sorted(e.items(),key=lambda x:(len(x[0]),x[0])))
if __name__=='__main__':
    for n in range(1,6):
        for w in product('MDU',repeat=n):
            w=''.join(w)
            if w in names or w[:-1] not in names: continue
            print(w,'=',show(w))
