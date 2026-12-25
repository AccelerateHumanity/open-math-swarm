# turn ltree2.json into Lean data with exact Farkas multipliers (checked here in integers, and again by Lean)
import json,sys,math
import numpy as np
from fractions import Fraction
from scipy.optimize import linprog
E=[1,2,4,8,15]; adj=lambda x,y:(x^y) in E
S5=[0,1,3,7,15]; U=[x for x in range(16) if x not in S5]; pos={x:i+1 for i,x in enumerate(U)}
J=json.load(open(sys.argv[1])); conds=J['conds']
def unit(x): 
    r=[0]*12; r[pos[x]]=1; return r
sub=lambda a,b:[x-y for x,y in zip(a,b)]
adds=lambda a,b:[x+y for x,y in zip(a,b)]
def fark(ctx,t):
    """d, [(i,k)] with d*t - sum k_i ctx_i >= 0 entrywise"""
    if all(q>=0 for q in t): return (1,[])
    m=len(ctx)
    r=linprog(np.ones(m),A_ub=np.array(ctx,float).T,b_ub=np.array(t,float),bounds=[(0,None)]*m,method='highs')
    assert r.status==0,(t,r.status)
    f=[Fraction(x).limit_denominator(60) for x in r.x]; d=1
    for q in f: d=d*q.denominator//math.gcd(d,q.denominator)
    k=[(i,int(q*d)) for i,q in enumerate(f) if q]
    e=[d*x for x in t]
    for i,q in k: e=[a-q*b for a,b in zip(e,ctx[i])]
    assert all(x>=0 for x in e),(t,k,e)
    return (d,k)
def farkpos(ctx,t):
    """d, k with d*t - 1 - sum k_i ctx_i >= 0 entrywise"""
    m=len(ctx); A=np.array(ctx,float).T
    # variables k_i, d ; minimise d + sum k
    A2=np.hstack([A,-np.array(t,float)[:,None]]); b=np.zeros(12); b[0]=-1
    r=linprog(np.ones(m+1),A_ub=A2,b_ub=b,bounds=[(0,None)]*(m+1),method='highs')
    assert r.status==0,(t,r.status)
    f=[Fraction(x).limit_denominator(60) for x in r.x]; q0=1
    for q in f: q0=q0*q.denominator//math.gcd(q0,q.denominator)
    d=int(f[-1]*q0); k=[(i,int(q*q0)) for i,q in enumerate(f[:-1]) if q]
    e=[d*x for x in t]; e[0]-=1
    for i,q in k: e=[a-q*b for a,b in zip(e,ctx[i])]
    assert d>0 and all(x>=0 for x in e),(t,k,e)
    return (d,k)
def pn(r):
    p=[];n=[]
    for i,q in enumerate(r):
        assert q==int(q); q=int(q)
        (p if q>0 else n).extend([i]*abs(q))
    return f"{p}, {n}".replace(' ','')
fs=lambda f:f"({f[0]},[{','.join(f'({i},{k})' for i,k in f[1])}])"
cnt=[0,0]
def leaf(ctx,l):
    kind,D=l; cnt[0]+=1
    if kind=='A':
        A=D; assert all(not adj(x,y) for x in A for y in A)
        t=[0]+[1 if x in A else -1 for x in U]
        return f".cl {list(A)} {fs(fark(ctx,t))}".replace(', ',',')
    D=[(a,b,[0]+[int(q) for q in f]) for a,b,f in D]
    ms=[f"({a},{b},({pn(f)}),{fs(fark(ctx,f))})" for a,b,f in D]
    load={x:[0]*12 for x in range(16)}
    for a,b,f in D: load[a]=adds(load[a],f); load[b]=adds(load[b],f)
    lr=[];lz=[]
    for z in U:
        f=fark(ctx,sub(unit(z),load[z]))
        if f!=(1,[]): lr.append(f"({z},{fs(f)})")
        if any(adj(z,a) and adj(z,b) for a,b,_ in D):
            f=fark(ctx,sub(load[z],unit(z)))
            if f!=(1,[]): lz.append(f"({z},{fs(f)})")
    for a,b,_ in D:
        assert a!=b and not adj(a,b)
        for a2,b2,_ in D: assert not(adj(a,a2) and adj(a,b2) and adj(b,a2) and adj(b,b2))
    tot=[0]*12
    for _,_,f in D: tot=adds(tot,f)
    return f".mt [{','.join(ms)}] [{','.join(lr)}] [{','.join(lz)}] {fs(farkpos(ctx,tot))}"
defs=[]
def rec(ctx,t):
    """returns (lean term, size)"""
    if t[0]=='leaf': return leaf(ctx,t[1]),1
    kind,a=conds[t[1]]; a=[0]+[int(q) for q in a]
    if kind=='gt': a[0]=-1
    neg=[-x for x in a]; neg[0]-=1
    l,s1=rec([a]+ctx,t[2]); r,s2=rec([neg]+ctx,t[3])
    s=f".sp ({pn(a)})\n ({l})\n ({r})"
    if s1+s2>=12 or s.count('.sp')>=12:
        defs.append(s); return f"T{len(defs)}",1
    return s,s1+s2
ctx0=[sub(unit(x),unit(y)) for x,y in J['rows']]
term,_=rec(ctx0,J['tree'])
out=''.join(f"def T{i+1} : Tree := {d}\n\n" for i,d in enumerate(defs))
if not term.startswith('T'): out+=f"def T{len(defs)+1} : Tree := {term}\n\n"; term=f"T{len(defs)+1}"
out+=f"def tree : Tree := {term}\n"
open('tree_data.txt','w').write(out)
print(cnt,len(defs),len(out),J['rows'])
