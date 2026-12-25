import sys
from kron import *; from lr import *
for m in range(3,7):
    G=square(stair(m),True); n=stair(m-2); A=square(n,True); h=(m,)+(1,)*(m-1); B=square(h)
    c=chi(hookD(m)); N=sum(stair(m))
    print(m,'eq cases',[l for l in G if G[l]<=abs(c.get(l,0))],flush=True)
    R=Counter()
    A=Counter(A)
    for nu,b in B.items():
        # conj trick not used
        for l,x in mulschur(A,nu).items() if len(nu)<=5 else mulschur(Counter({tuple(sum(1 for y in l if y>i) for i in range(l[0])):x for l,x in A.items()}),tuple(sum(1 for y in nu if y>i) for i in range(nu[0]))).items():
            if len(nu)>5: l=tuple(sum(1 for y in l if y>i) for i in range(l[0]))
            R[l]+=x*b
    bad=[(l,R[l],G.get(l,0)) for l in R if R[l]>G.get(l,0)]
    print(m,'violations of R<=G',len(bad),bad[:20],'missing in R',[l for l in G if l not in R][:20],flush=True)
    tight=[(l,R[l]) for l in R if R[l]==G[l]]; print('tight',tight[:20],flush=True)
