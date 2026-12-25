"""Independent recheck of the counterexample (own code, exact arithmetic).
Words are rewritten by x_j x_i -> x_i x_j + d_ij (i<j); operators on Q[X] act on coefficient lists."""
from fractions import Fraction as Fr
from itertools import combinations
def add(p,q,c=1):
    r=dict(p)
    for k,v in q.items():
        r[k]=r.get(k,0)+c*v
        if r[k]==0: del r[k]
    return r
def nf(p,d):
    out={}; todo=dict(p)
    while todo:
        w,c=todo.popitem()
        for t in range(len(w)-1):
            if w[t]>w[t+1]:
                j,i=w[t],w[t+1]
                for w2,c2 in ((w[:t]+(i,j)+w[t+2:],c),(w[:t]+w[t+2:],c*d(i,j))):
                    todo=add(todo,{w2:c2})
                break
        else: out=add(out,{w:c})
    return out
def mul(p,q,d):
    r={}
    for a,x in p.items():
        for b,y in q.items(): r=add(r,{a+b:x*y})
    return nf(r,d)
d=lambda i,j:Fr(j-i)
for n in range(3,9):
    # overlap (diamond) check: both reductions of x_k x_j x_i agree, so ordered monomials are a basis
    for i,j,k in combinations(range(1,n+1),3):
        l=nf(add({(j,k,i):1},{(i,):d(j,k)}),d); r=nf(add({(k,i,j):1},{(k,):d(i,j)}),d)
        assert l==r
    x={i:{(i,):Fr(1)} for i in range(1,n+1)}
    z=add(add(x[1],x[2],-2),x[3])
    for j in x: assert add(mul(x[j],z,d),mul(z,x[j],d),-1)=={}
    zz=mul(z,z,d); f=dict(x); f[1]=add(x[1],zz)
    for i,j in combinations(range(1,n+1),2):
        assert d(i,j)!=0
        assert add(mul(f[j],f[i],d),mul(f[i],f[j],d),-1)=={():d(i,j)}
    phiz=add(add(f[1],f[2],-2),f[3]); assert phiz==add(z,zz)
    # representations rho_s on Q[X]; vectors X^m, m<=12
    def op(i,s,v):
        r=[Fr(0)]*(len(v)+1)
        for m,c in enumerate(v):
            r[m+1]+=c
            if m: r[m-1]+=i*m*c
            if i==1: r[m]+=s*c
        return r
    def act(p,s,v):
        r={}
        for w,c in p.items():
            u=v
            for g in reversed(w): u=op(g,s,u)
            for m,e in enumerate(u):
                r[m]=r.get(m,0)+c*e
        return {m:e for m,e in r.items() if e}
    for m in range(13):
        v=[Fr(0)]*m+[Fr(1)]; V={m:Fr(1)}
        for s in (Fr(0),Fr(-1),Fr(5,3)):
            for i,j in combinations(range(1,n+1),2):
                assert act({(j,i):1,(i,j):-1,():-d(i,j)},s,v)=={}
            assert act(z,s,v)=={k:s*e for k,e in V.items() if s}
        for i in x: assert act(f[i],Fr(0),v)==act(f[i],Fr(-1),v)
        assert act(x[1],Fr(0),v)!=act(x[1],Fr(-1),v)
    print("n =",n,"ok")
