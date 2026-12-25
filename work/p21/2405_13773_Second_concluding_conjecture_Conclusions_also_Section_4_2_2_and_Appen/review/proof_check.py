# Independent recheck (exact rationals, no import of the author's code).
import itertools, sys
from fractions import Fraction as F
def rank(M):
    M=[[F(a) for a in r] for r in M]; r=0
    for c in range(len(M[0]) if M else 0):
        p=next((i for i in range(r,len(M)) if M[i][c]),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]
        M[r]=[a/M[r][c] for a in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]:
                f=M[i][c]; M[i]=[a-f*b for a,b in zip(M[i],M[r])]
        r+=1
    return r
def full(n,t,S):
    """rank of ALL tight constraints in the full arc space, no reduction to the support"""
    A=[(i,j) for i in range(n) for j in range(n) if i!=j]
    x={a:F(1,2) if a in S else F(0) for a in A}
    dot=lambda r:sum(c*x[a] for c,a in zip(r,A))
    G=[]  # rows (r,b): r.x>=b ; equalities as two
    cuts=[]
    for k in range(1,n):
        for W in itertools.combinations(range(1,n),k):
            if min(W)<t: cuts.append(([int(j in W and i not in W) for i,j in A],1,W))
    box=[([int(a==e) for a in A],0) for e in A]+[([-int(a==e) for a in A],-1) for e in A]
    inn=lambda v:[int(j==v) for i,j in A]
    root=(inn(0),0)
    deg=[([-c for c in inn(v)],-1) for v in range(1,n)]
    st=[([int(i==v)-2*int(j==v) for i,j in A],0) for v in range(t,n)]
    allr=[(r,b) for r,b,_ in cuts]+box+deg+st+[root]
    assert all(dot(r)>=b for r,b in allr) and dot(root[0])==0
    assert all(any(v in a for a in S) for v in range(n))
    tight=[r for r,b in allr if dot(r)==b]
    tc=[r for r,b,_ in cuts if dot(r)==b]
    zero=[r for r,b in box if b==0 and dot(r)==0]
    print("n,t",n,t,"cuts",len(cuts),"tight cuts",[W for r,b,W in cuts if dot(r)==b] if n==6 else len(tc),
      "| rank P_CM",rank(tight),"/",len(A),"| rank cuts+root+x>=0",rank(tc+zero),
      "| Steiner indeg",[sum(a[1]==v for a in S) for v in range(t,n)],"2cycle",any((j,i) in S for i,j in S))
P=lambda s:{tuple(map(int,a)) for a in s.split()}
full(6,5,P("01 05 14 23 35 42 51 52 53 54"))
full(7,5,P("01 51 02 52 03 53 04 54 05 65"))
S10=P("61 71 72 82 73 93 64 84 05 95 56 97 98 09 69")
full(10,6,S10)
# exact optimality certificate for n=10: find metric c, dual z by LP, then round and verify exactly
from scipy.optimize import linprog
import numpy as np
n,t=10,6; E={e:i for i,e in enumerate(itertools.combinations(range(n),2))}; ec=lambda i,j:E[min(i,j),max(i,j)]
T=[W for k in range(1,n) for W in itertools.combinations(range(1,n),k) if min(W)<t and sum(i not in W and j in W for i,j in S10)==2]
N=len(E)+len(T); Au=[];bu=[];Ae=[];be=[]
for i,j in itertools.permutations(range(n),2):
    if i<j:
        for k in range(n):
            if k not in(i,j):
                r=np.zeros(N); r[ec(i,j)]+=1; r[ec(i,k)]-=1; r[ec(k,j)]-=1; Au.append(r);bu.append(0)
    if j==0: continue
    r=np.zeros(N); r[ec(i,j)]=-1
    for k,W in enumerate(T):
        if j in W and i not in W: r[len(E)+k]=1
    (Ae if (i,j) in S10 else Au).append(r);(be if (i,j) in S10 else bu).append(0)
obj=np.r_[np.zeros(len(E)),np.ones(len(T))]
R=linprog(obj,A_ub=np.array(Au),b_ub=bu,A_eq=np.array(Ae),b_eq=be,bounds=[(1,2)]*len(E)+[(0,None)]*len(T),method="highs-ds")
print(R.message)
q=[F(v).limit_denominator(60) for v in R.x]
ok=lambda A,b,eq:all((lambda s:s==0 if eq else s<=0)(sum(F(int(c))*q[i] for i,c in enumerate(r) if c)) for r in A)
print("exact cert:",ok(Ae,be,1),ok(Au,bu,0),min(q[:45])>=1,min(q[45:])>=0,"value",sum(q[45:]),"cost.x",sum(q[ec(*a)] for a in S10)/2, "cost values",sorted(set(q[:45])))
