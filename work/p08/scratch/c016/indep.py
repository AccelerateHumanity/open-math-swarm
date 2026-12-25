# independent check: expand product directly with truncated series
from math import comb
N=130
def mul(A,B):
    C=[0]*(N+1)
    for i,x in enumerate(A):
        if x:
            for j in range(0,N+1-i): C[i+j]+=x*B[j]
    return C
def inv_one_minus(d,power=1):  # 1/(1-q^d)^power
    S=[1]+[0]*N
    for _ in range(power):
        for i in range(d,N+1): S[i]+=S[i-d]
    return S
def one_minus(d):
    S=[1]+[0]*N; S[d]=-1 if d<=N else 0
    return S
k=2; K=2*k+1
F=[1]+[0]*N
for n in range(1,N+1):
    F=mul(F,one_minus(2*n)) if 2*n<=N else F
    F=mul(F,one_minus(K*n)) if K*n<=N else F
    F=mul(F,inv_one_minus(n,3))
    if 2*K*n<=N: F=mul(F,inv_one_minus(2*K*n,1))
print(F[:12])
m=4; n=109
print(sum((-1)**(j+m)*comb(2*m,j)*F[n+j]*F[n+2*m-j] for j in range(2*m+1))//2)
