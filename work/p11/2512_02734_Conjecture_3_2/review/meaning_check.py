"""Exact comparison of the Lean definition IsB0 with the definitions in the literature on symmetric tensors:
 lean  : conditions (3),(4) of arXiv:2512.02734 as written in solution.lean
 full  : conditions (18),(19) of arXiv:2502.06447 (four sums, max of four entries)
 short : condition (21) of arXiv:2502.06447 (symmetric case)
and least eigenvalue of the unfolding for tensors that satisfy lean."""
import random, itertools
from fractions import Fraction as F
import numpy as np
random.seed(1)
def tensor(m,n,f):
    A={}
    for i,j,k,l in itertools.product(range(m),range(n),range(m),range(n)):
        if (i,j,k,l) not in A:
            v=f(i,j,k,l)
            for t in ((i,j,k,l),(k,j,i,l),(i,l,k,j),(k,l,i,j)): A[t]=v
    for (i,j,k,l),v in A.items(): assert v==A[k,j,i,l]==A[k,l,i,j]
    return A
def preds(A,m,n):
    R,C=range(m),range(n)
    b=lambda i,j,k,l: 0 if (i,j)==(k,l) else A[i,j,k,l]
    lean=full=short=True
    for i in R:
        for j in C:
            s1=sum(A[i,j,p,q] for p in R for q in C); s2=sum(A[i,q,p,j] for p in R for q in C)
            s3=sum(A[p,j,i,q] for p in R for q in C); s4=sum(A[p,q,i,j] for p in R for q in C)
            T=s1+s2; U=T+s3+s4
            lean&= T>=0 and all(F(T,2*m*n)>=max(b(i,j,p,q),b(i,r,p,j)) for p in R for q in C for r in C)
            full&= U>=0 and all(F(U,4*m*n)>=max(b(i,j,p,q),b(p,j,i,q),b(i,r,p,j),b(p,r,i,j)) for p in R for q in C for r in C)
            short&= s1>=0 and all(F(s1,m*n)>=b(i,j,p,q) for p in R for q in C)
    return lean,full,short
cnt=[0,0]; mn=1e9
for _ in range(6000):
    m,n=random.randint(1,3),random.randint(1,3)
    lo=random.choice([-2,0,1]); D=random.randint(0,12)
    A=tensor(m,n,lambda i,j,k,l: random.randint(0,D+2) if (i,j)==(k,l) else random.randint(lo,2))
    p=preds(A,m,n); assert p[0]==p[1]==p[2]; cnt[p[0]]+=1
    if p[0]:
        M=np.array([[A[i,j,k,l] for k in range(m) for l in range(n)] for i in range(m) for j in range(n)],float)
        mn=min(mn,np.linalg.eigvalsh(M)[0])
print("lean/full/short agree on all; B0 false,true:",cnt,"least eigenvalue over B0:",mn)
print("all-ones 3x3 is B0:",preds(tensor(3,3,lambda *a:1),3,3)," -identity is B0:",preds(tensor(2,2,lambda i,j,k,l:-((i,j)==(k,l))),2,2))
