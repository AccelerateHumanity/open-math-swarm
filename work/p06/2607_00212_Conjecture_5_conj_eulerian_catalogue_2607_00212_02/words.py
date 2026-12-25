# Abstract tours: cyclic word of vertex visits with arc lengths. A state is a tuple of (vertex, arclength to next).
# good(T): exist edge positions p,q s.t. the two-arc reflected periodic colouring has slack at both e_p,e_q.
import itertools,sys
from functools import lru_cache
def good(T):
    m=sum(a for _,a in T)
    if m%3==0: return True
    # times
    t=0;tm=[]
    for v,a in T: tm.append((v,t)); t+=a   # time t: between e_t and e_{t+1}; e_t joins time t-1 and t
    at=dict((t,v) for v,t in tm)
    vis={}
    for v,t in tm: vis.setdefault(v,[]).append(t)
    cand=sorted({x%m for _,t in tm for x in(t,t+1)})
    def ok(p,q): # colour dist: from p forward up to q, + ; else backward
        def col(e):
            j=(e-p)%m; k=(q-p)%m
            return j%3 if j<=k else (m-j)%3
        for t0 in (p,(p-1)%m):
            if t0 in at:
                for t in vis[at[t0]]:
                    if t!=t0 and col(t)!=1 and col((t+1)%m)!=1: return True
        return False
    for p in cand:
        for q in cand:
            if (2*(q-p)-m)%3==0 and p!=q:
                k=(q-p)%m
                if (2*k-m)%3: continue
                if ok(p,q) and ok(q,p): return True
    return False
def canon(T):
    n=len(T); R=[]
    V=[v for v,_ in T];A=[a for _,a in T]
    for V2,A2 in ((V,A),(V[::-1],A[::-1][1:]+[A[-1]] if False else [A[(n-2-i)%n] for i in range(n)])):
        for r in range(n): R.append(tuple((V2[(r+i)%n],A2[(r+i)%n]) for i in range(n)))
    return min(R)
def nbrs(T):
    n=len(T)
    for i in range(n):
        for j in range(i+1,n):
            if T[i][0]==T[j][0]:
                V=[v for v,_ in T];A=[a for _,a in T]
                V2=V[:]; V2[i+1:j]=V[i+1:j][::-1]
                A2=A[:]; A2[i:j]=A[i:j][::-1]
                yield canon(tuple(zip(V2,A2)))
def solvable(T):
    T=canon(T); seen={T}; st=[T]
    while st:
        x=st.pop()
        if good(x): return True
        for y in nbrs(x):
            if y not in seen: seen.add(y); st.append(y)
    return False
if __name__=="__main__":
    for w in sys.argv[2:]:
        for r in (1,2):
            bad=[];tot=0
            for L in itertools.product(eval(sys.argv[1]),repeat=len(w)):
                if sum(L)%3!=r: continue
                tot+=1
                if not solvable(tuple(zip(w,L))): bad.append(L)
            print(w,"m mod 3 =",r,"unsolvable",len(bad),"of",tot,bad[:12])
