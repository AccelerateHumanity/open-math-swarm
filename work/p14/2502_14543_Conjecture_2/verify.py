"""Exact integer check: eigenfunctions of H(n,3), eigenvalue 3n, with exactly 3 strong nodal domains.
F(x,0)=K f(x), F(x,2)=f(x+e), F(x,1)=-K f(x)-f(x+e), e = unit vector of coordinate 2."""
from itertools import product
def nb(v):
    for i in range(len(v)):
        for a in range(3):
            if a!=v[i]: yield v[:i]+(a,)+v[i+1:]
def comps(F):
    out=[]
    for s in (1,-1):
        S={v for v in F if F[v]*s>0}; r=[]
        while S:
            st=[S.pop()]; c=1
            while st:
                for w in nb(st.pop()):
                    if w in S: S.remove(w); st.append(w); c+=1
            r.append(c)
        out.append(sorted(r))
    return out
def check(F,n):
    assert any(F.values())
    for v in F: assert 3*n*F[v]==sum(F[v]-F[w] for w in nb(v))
g=[[-4,1,3],[1,1,-2],[3,-2,-1]]
f={(a,b):g[a][b] for a in range(3) for b in range(3)}
for n in range(2,10):
    check(f,n); c=comps(f); print(n,"SND =",len(c[0])+len(c[1]),"sizes +/-:",c)
    assert len(c[0])==1 and len(c[1])==2
    if n==3: print("  n=3 lexicographic:",[f[v] for v in sorted(f)])
    T=lambda x:(x[0],(x[1]+1)%3)+x[2:]
    K=1
    while any(K*abs(f[x])<=abs(f[T(x)]) for x in f): K+=1
    F={}
    for x in f: F[x+(0,)]=K*f[x]; F[x+(2,)]=f[T(x)]; F[x+(1,)]=-K*f[x]-f[T(x)]
    f=F
w=[11,-1,-10,-25,19,6,14,-18,4,-5,4,1,13,-6,-7,-8,2,6,-6,-3,9,12,-13,1,-6,16,-10]
W=dict(zip(product(range(3),repeat=3),w)); check(W,3); print("second n=3 witness:",comps(W))
