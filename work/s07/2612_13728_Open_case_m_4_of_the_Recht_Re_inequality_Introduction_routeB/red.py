# reduced cone in basis: words in S and B_i (sum B_i=0), each index occurring >=2 times
import sympy as sp, itertools
n=sp.Symbol('n')
# poly: dict (word tuple of letters) -> coef; letters 'S' or index strings. term deltas resolved by substitution
def canon(w):
    d={};return tuple('S' if x=='S' else d.setdefault(x,len(d)) for x in w)
def red(terms,free):
    """terms: list (coef, deltas[(x,y)], word); sum over indices in free"""
    out={}
    for c,ds,w in terms:
        par={x:x for x in free}
        def f(x):
            while par[x]!=x:x=par[x]
            return x
        for x,y in ds: par[f(x)]=f(y)
        w=tuple('S' if x=='S' else f(x) for x in w)
        roots={f(x) for x in free}
        z=False
        for r in roots:
            k=w.count(r)
            if k==1: z=True;break
            if k==0: c=c*n
        if z: continue
        cw=canon(w); out[cw]=sp.together(out.get(cw,0)+c)
    return {k:sp.factor(v) for k,v in out.items() if sp.simplify(v)!=0}
def mul(a,b): return [(c*e,ds+es,w+v) for c,ds,w in a for e,es,v in b]
def star(a): return [(c,ds,w[::-1]) for c,ds,w in a]
def ren(a,m): return [(c,[(m.get(x,x),m.get(y,y)) for x,y in ds],tuple(m.get(x,x) for x in w)) for c,ds,w in a]
def neg(a): return [(-c,d,w) for c,d,w in a]
o=sp.Integer(1)
S=[(o,[],('S',))]; I=[(o,[],())]
def B(i): return [(o,[],(i,))]
def A(i): return [(1/n,[],('S',)),(o,[],(i,))]
DD=I+neg(S)
b=[(o,[('x','x')],('x','x'))] # handled w/ renamed summation index below
def gram(vs,free,extra=()):  # Y-block: sum_free v_a^* v_b
    k=len(vs);M=[[None]*k for _ in range(k)]
    for a in range(k):
        for c in range(k):
            va=ren(vs[a],{'x':'x1'});vc=ren(vs[c],{'x':'x2'})
            fr=set(free)
            ts=[]
            for t in mul(star(va),vc):
                fs=set(free)|{x for x in t[2] if x in('x1','x2')}
                ts.append((red([t],fs)))
            M[a][c]=addd(ts)
    return M
def addd(ts,cs=None):
    out={}
    for i,t in enumerate(ts):
        for k,v in t.items(): out[k]=out.get(k,0)+v*(1 if cs is None else cs[i])
    return {k:sp.factor(v) for k,v in out.items() if sp.simplify(v)!=0}
def gramG(gs,free): # sum_free [ sum_i g_i^*A_i g'_i - (sum_i A_i g_i)^*(sum A_j g'_j)]
    k=len(gs);M=[[None]*k for _ in range(k)]
    for a in range(k):
        for c in range(k):
            t1=red(mul(mul(star(gs[a]),A('i')),gs[c]),set(free)|{'i'})
            ga=ren(gs[a],{'i':'i1'});gc=ren(gs[c],{'i':'i2'})
            t2=red(mul(mul(star(ga),A('i1')),mul(A('i2'),gc)),set(free)|{'i1','i2'})
            M[a][c]=addd([t1,t2],[1,-1])
    return M
def gramH(ws,free):
    k=len(ws)
    return [[red(mul(mul(star(ws[a]),DD),ws[c]),free) for c in range(k)] for a in range(k)]
bx=[(o,[],('x','x'))]
P=lambda i,m:[(o,[(i,m)],()),(-1/n,[],())]
sym=lambda a,c:[(o,[],(a,c)),(o,[],(c,a))]
blocks={}
blocks['Y0']=(['D','DS','b'],gram([DD,mul(DD,S),bx],[]))
blocks['Y1']=(['B','BS','SB','B2-b/n'],gram([B('m'),mul(B('m'),S),mul(S,B('m')),[(o,[],('m','m')),(-1/n,[],('x','x'))]],['m']))
blocks['Yanti']=(['[Bi,Bj]'],gram([[(o,[],('m','k')),(-o,[],('k','m'))]],['m','k']))
blocks['Ysym']=(['sym'],[[ {(0,1,1,0):sp.Rational(1,2),(0,1,0,1):sp.Rational(1,2),(0,0,0,0):-n/(n-2),(0,0,1,1):sp.factor(1/(n-2)-1/(n-1))} ]])
blocks['G0']=(['1','S','B_i'],gramG([I,S,B('i')],[]))
blocks['G1']=(['B_m','e_im(1-S)','e_im B_i'],gramG([B('m'),mul(P('i','m'),DD),mul(P('i','m'),B('i'))],['m']))
# tensors delta_im B_k: sym/anti traceless parts: use full tensors (redundant but valid): g^{mk}_i = d_im B_k +- d_ik B_m
blocks['Ganti']=(['anti'],gramG([[(o,[('i','m')],('k',)),(-o,[('i','k')],('m',))]],['m','k']))
blocks['Gsym']=(['symfull'],gramG([[(o,[('i','m')],('k',)),(o,[('i','k')],('m',))]],['m','k']))
blocks['H0']=(['1','S'],gramH([I,S],[]))
blocks['H1']=(['B'],gramH([B('m')],['m']))
K=(n-2)*(n-3)/n**2; L=(n-3)/n; c=(n-1)*(n-2)*(n-3)/n**3
W={('S',)*4:c}
for p in itertools.combinations(range(4),2):
    w=['S']*4
    for x in p:w[x]=0
    W[tuple(w)]=-K
for p in range(4):
    w=[0]*4;w[p]='S';W[tuple(w)]=2*L
W[(0,0,0,0)]=sp.Integer(-6)
for w in[(0,0,1,1),(0,1,1,0),(0,1,0,1)]:W[w]=sp.Integer(1)
target={k:-v for k,v in W.items()};target[()]=c
if __name__=='__main__':
    for nm,(l,M) in blocks.items():
        for a in range(len(l)):
            for d in range(a,len(l)):
                print(nm,l[a],l[d],{''.join(map(str,k)):v for k,v in M[a][d].items()})
