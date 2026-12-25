# Recompute genus and generating number straight from the paper's definitions, enumerating
# G_N by its defining equations x23=x12, 2*x13=x12*(x12-1) (no use of the parametrisation).
def mul(A,B): return tuple(tuple(sum(A[i][k]*B[k][j] for k in range(3)) for j in range(3)) for i in range(3))
N=60
M=[]
for a in range(N+1):
    for c in range(N*(N-1)//2+1):
        if 2*c==a*(a-1): M.append(((1,a,c),(0,1,a),(0,0,1)))
assert len(M)==N+1
for g in range(1,9):
    inS=lambda x: x[0][1]%2==0 or x[0][1]>=2*g+1
    S=[x for x in M if inS(x)]
    small=[x for x in S if x[0][1]<=N//2]
    assert all(mul(x,y) in S for x in small for y in small)
    holes=[x for x in M if not inS(x)]
    r=next(k for k in range(1,10**5) if all(inS(x) for x in M if max(map(max,x))>=k))
    print("genus",len(holes),"r",r,"floor(r/2)",r//2,"lower",r//2<=len(holes),"upper",len(holes)<r**1)
