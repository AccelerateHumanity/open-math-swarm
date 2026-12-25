"""Builds the nilpotent graph directly from Definition 4.1 of arXiv:2506.19758
(subalgebra closure + lower central series) for small Lie algebras."""
from itertools import product, combinations
def span(vs,q,n):
    S={(0,)*n}
    for v in vs:
        if v not in S:
            S={tuple((a+c*b)%q for a,b in zip(s,v)) for s in S for c in range(q)}
    return S
def run(name,q,n,br):
    E=list(product(range(q),repeat=n)); zero=(0,)*n
    add=lambda x,y:tuple((a+b)%q for a,b in zip(x,y))
    assert all(br(x,x)==zero for x in E)
    B=[tuple(int(i==j) for j in range(n)) for i in range(n)]
    for x,y,z in product(E,B,B):
        assert br(add(x,y),z)==add(br(x,z),br(y,z)) and br(z,add(x,y))==add(br(z,x),br(z,y))
    for x,y,z in product(B,repeat=3):
        assert add(add(br(x,br(y,z)),br(y,br(z,x))),br(z,br(x,y)))==zero
    def nilp(S):
        T=S
        while True:
            U=span({br(a,b) for a in T for b in S},q,n)
            if len(U)==1: return True
            if U==T: return False
            T=U
    memo={}
    def adj(x,y):
        S=span([x,y],q,n)
        while True:
            T=span(list(S)+[br(a,b) for a in S for b in S],q,n)
            if T==S: break
            S=T
        S=frozenset(S)
        if S not in memo: memo[S]=nilp(S)
        return memo[S]
    A={(x,y):adj(x,y) for x in E for y in E}
    nil=[x for x in E if all(A[x,y] for y in E)]
    V=[x for x in E if x not in nil]
    N={x:[y for y in V if y!=x and A[x,y]] for x in V}
    col={};ok=True;comps=[]
    for s in V:
        if s in col: continue
        col[s]=0;st=[s];c=0
        while st:
            u=st.pop();c+=1
            for w in N[u]:
                if w not in col: col[w]=1-col[u];st.append(w)
                elif col[w]==col[u]: ok=False
        comps.append(c)
    print(name,"| non-nilpotent:",not nilp(set(E)),"| |nil|",len(nil),"| vertices",len(V),"edges",sum(map(len,N.values()))//2,"components",sorted(comps),"| bipartite",ok)
def cross(x,y,q): return tuple((x[i]*y[j]-x[j]*y[i])%q for i,j in((1,2),(2,0),(0,1)))
run("W=K+F2",2,4,lambda x,y:cross(x,y,2)+(0,))
run("K",2,3,lambda x,y:cross(x,y,2))
for q in(2,3): run(f"r2(F{q})",q,2,lambda x,y,q=q:(0,(x[0]*y[1]-x[1]*y[0])%q))
# t(2,q): (a,b,d) = [[a,b],[0,d]]
for q in(2,3): run(f"t(2,F{q})",q,3,lambda x,y,q=q:(0,(x[0]*y[1]+x[1]*y[2]-y[0]*x[1]-y[1]*x[2])%q,0))
run("so3(F3)=sl2(F3)",3,3,lambda x,y:cross(x,y,3))
