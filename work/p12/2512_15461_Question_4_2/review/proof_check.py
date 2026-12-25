"""Independent recomputation for the PROOF review (written from the Lean definitions).
A: rebuild the Lean graph Ed(n,k), check it and each counting lemma.
B: exact ex(n,3), ex(8..9,4) by CP-SAT with explicit forbidden matchings."""
import sys
from itertools import combinations
def pt(n,k,j):
    if n+1<=k*k: return j*(n+1)//k
    return n+1-k if j==k-1 else j*k
def Ed(n,k,u,w):
    return (1<=u<w<=n and any(u<=pt(n,k,j)<=w for j in range(1,k))
      and (not u+k<=w or u<=k//2 or max(0,n-max(0,k-1-k//2))<w)
      and (not(k>=4 and w==u+1) or not(k<=u and u+k<=n)))
def chain(L):
    # longest list with both coordinates strictly increasing
    best={}; r=0
    for (a,b) in sorted(L):
        v=1+max((c for (p,q),c in best.items() if p<a and q<b),default=0)
        best[(a,b)]=v; r=max(r,v)
    return r
def maxsep(E):
    last=0;c=0
    for x,y in sorted(E,key=lambda e:e[1]):
        if x>last: c+=1; last=y
    return c
def maxnest(E): return chain([(x,-y) for x,y in E])
def maxcross(E):
    r=0
    for x,y in E:
        r=max(r,1+chain([(a,b) for a,b in E if x<a<y<b]))
    return r
def partA():
    cnt=0
    for k in range(3,8):
        for n in range(2*k,k*k+4):
            E=[(u,w) for u in range(1,n+1) for w in range(u+1,n+1) if Ed(n,k,u,w)]
            assert max(maxsep(E),maxnest(E),maxcross(E))<=k-1,(n,k)
            assert len(E)>(k-1)*n,(n,k)
            X=[0]*n
            for u,w in E: X[w-u]+=1
            for l in range(1,k):
                if l!=1 or k==3: assert X[l]>=min(n-l,(k-1)*(l+1))
            assert X[1]+n+1-2*k>=2*(k-1)
            for l in range(k,n): assert X[l]>=min(n-l,k-1)
            assert sum(2*k-l for l in range(1,k))<sum(X[1:k])+k-1
            cnt+=1
    # counting only, larger k
    for k in range(8,15):
        for n in list(range(2*k,2*k+6))+list(range(k*k-4,k*k+4)):
            m=sum(Ed(n,k,u,w) for u in range(1,n+1) for w in range(u+1,n+1))
            assert m>(k-1)*n; cnt+=1
    print("A ok, pairs checked:",cnt,flush=True)
def f(n,k):
    C=lambda m:m*(m-1)//2
    return C(n-k+1)-C(n-2*k+2)+sum(min(n-l,(k-1)*(l+1)) for l in range(1,k))
def ex(n,k,nest=True):
    from ortools.sat.python import cp_model
    M=cp_model.CpModel(); e={p:M.NewBoolVar(str(p)) for p in combinations(range(1,n+1),2)}
    for S in combinations(range(1,n+1),2*k):
        fam=[[(S[2*i],S[2*i+1]) for i in range(k)],[(S[i],S[i+k]) for i in range(k)]]
        if nest: fam.append([(S[i],S[2*k-1-i]) for i in range(k)])
        for F in fam: M.AddBoolOr([e[p].Not() for p in F])
    M.Maximize(sum(e.values())); s=cp_model.CpSolver(); s.parameters.num_workers=2; s.parameters.max_time_in_seconds=150
    r=s.Solve(M); return s.StatusName(r),int(s.ObjectiveValue()),int(s.BestObjectiveBound())
partA()
for k,n in [(3,6),(3,7),(3,8),(3,9),(3,10),(4,8),(4,9),(4,10)]:
    print("B k,n",k,n,"(k-1)n",(k-1)*n,"f",f(n,k),"ex",ex(n,k),"without Nest",ex(n,k,False),flush=True)
