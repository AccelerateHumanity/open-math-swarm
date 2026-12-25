# Independent recomputation: hooks from h/e products in exact integers, no tableaux, no shared code.
import itertools
from collections import defaultdict
from fractions import Fraction
from math import comb, factorial, prod
import sympy as sp
def mul(*ps):
    r=ps[0]
    for q in ps[1:]:
        o=defaultdict(int)
        for a,c in r.items():
            for b,d in q.items(): o[tuple(map(sum,zip(a,b)))]+=c*d
        r={k:v for k,v in o.items() if v}
    return r
def lin(*cp):
    o=defaultdict(int)
    for c,p in cp:
        for k,v in p.items(): o[k]+=c*v
    return {k:v for k,v in o.items() if v}
def expo(n,d): return [e for e in itertools.product(range(d+1),repeat=n) if sum(e)==d]
def h(n,d): return {e:1 for e in expo(n,d)} if d>=0 else {}
def el(n,d): return {e:1 for e in expo(n,d) if max(e)<=1} if d>=0 else {}
def H(n,a,b): return lin(*[((-1)**i,mul(h(n,a+1+i),el(n,b-i))) for i in range(b+1)])
def terms(n): # (coeff, product) for lambda=(3,3,3,3)=(2,1,0|3,2,1), rows a, columns b
    return [(2,mul(H(n,2,3),H(n,1,2),H(n,0,1))),(-1,mul(H(n,2,2),H(n,1,1),H(n,0,3))),(-1,mul(H(n,2,1),H(n,1,3),H(n,0,2)))]
for n in (4,):
    for a in range(3):
        for b in (1,2,3):
            P=H(n,a,b)
            for e in expo(n,a+b+1):
                assert P.get(e,0)==comb(sum(x>0 for x in e)-1,b)
T=terms(4); f=lin(*T); base=(4,3,2,1)
def add(*idx):
    e=list(base)
    for i in idx: e[i]+=1
    return tuple(e)
Q=[[f.get(add(i,j),0) for j in range(4)] for i in range(4)]
print("Q",Q)
print("breakdown (P1=H23H12H01, P2=H22H11H03, P3=H21H13H02)")
for i in range(4):
    for j in range(i,4): print(add(i,j),[t[1].get(add(i,j),0) for t in T],Q[i][j])
M=sp.Matrix(Q); v=sp.Matrix([12,-6,1,0]); w=sp.Matrix([-6,4,0,1])
print("gram",(v.T*M*v)[0],(v.T*M*w)[0],(w.T*M*w)[0],"charpoly",M.charpoly().as_expr(),"eig",[float(r) for r in sp.Poly(M.charpoly().as_expr()).nroots()])
# literal differentiation of N(f)
x=sp.symbols('x1:5')
N=sum(sp.Rational(c,prod(map(factorial,e)))*prod(a**b for a,b in zip(x,e)) for e,c in f.items())
q=sp.expand(sp.diff(N,x[0],4,x[1],3,x[2],2,x[3],1)); print("q",q); assert sp.hessian(q,x)==M
S=set(f); print("deg",{sum(e) for e in S},"min coeff",min(f.values()),"terms",len(S),"max exps",max(S))
def mc(S):
    for a in S:
        for b in S:
            for i in range(4):
                if a[i]>b[i] and not any(a[j]<b[j] and tuple(a[k]-(k==i)+(k==j) for k in range(4)) in S for j in range(4)): return False
    return True
print("Mconvex",mc(S))
# factorisation f=e4*g in 4 variables
g=lin((2,mul(h(4,2),H(4,1,2),el(4,2))),(-1,mul(H(4,2,2),H(4,1,1))),(-1,mul(h(4,1),H(4,2,1),el(4,3))))
assert mul(el(4,4),g)==f; print("f=e4*g ok")
