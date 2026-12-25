# Exact check (rational LDL^T inertia, Sylvester) of the n = 19 eigenvalue bounds.
from fractions import Fraction as F
def count_below(n,t,s):
    """number of Laplacian eigenvalues of B_n^t that are < s (requires nonzero pivots)"""
    A=[[F(0)]*n for _ in range(n)]
    for a,b in [(0,i) for i in range(1,t+2)]+[(i,i+1) for i in range(t+1,n-1)]:
        A[a][a]+=1;A[b][b]+=1;A[a][b]-=1;A[b][a]-=1
    for i in range(n): A[i][i]-=s
    neg=0
    for k in range(n):
        p=A[k][k]; assert p!=0; neg+=p<0
        for i in range(k+1,n):
            f=A[i][k]/p
            if f:
                for j in range(k,n): A[i][j]-=f*A[k][j]
    return neg
M=10**6
u7,L7,l8,U8=F(35467,M),F(9018480,M),F(39388,M),F(10014270,M)
print("B_19^7: mu_18 < u7:",count_below(19,7,u7)>=2,"  mu_1 > L7:",count_below(19,7,L7)<=18)
print("B_19^8: mu_18 > l8:",count_below(19,8,l8)==1,"  mu_1 < U8:",count_below(19,8,U8)==19)
print("U8/l8 < L7/u7:",U8/l8<L7/u7,float(U8/l8),float(L7/u7))
