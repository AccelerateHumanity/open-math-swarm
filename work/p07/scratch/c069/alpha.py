# brute check of the state recursion's c_{k,p} monotonicity and numeric lambda_U, lambda_V strictness via the shift embedding
import itertools,numpy as np
def avoid(p):
    n=len(p)
    return not any(p[i]<p[k]<p[j] for i in range(n) for j in range(i+1,n) for k in range(j+1,n))
def rec(m,N):
    # T[p][q](n)= # pi in A_n^{(m)}, n-first<=p, n-last<=q ; brute
    T={}
    for n in range(1,N+1):
        L=[(n-p[0],n-p[-1]) for p in itertools.permutations(range(1,n+1)) if all(abs(p[i]-p[i+1])<=m for i in range(n-1)) and avoid(p)]
        T[n]=L
    return T
# c_{k,p}: left block size k-1 (order type any adjacent-OK, 132 avoiding) + max: first within p of n, last of L within m of n
def c(m):
    C={}
    for k in range(1,m+1):
        pr=[p for p in itertools.permutations(range(1,k)) if avoid(p)] # diffs<=k-2<m automatically
        for p in range(m): C[k,p]= 1 if k==1 else sum(1 for s in pr if k-s[0]<=p)
    return C
def mats(m,x):
    C=c(m);U=list(range(m));V=[(p,q) for p in range(m) for q in range(m) if q<p]+[(p,m-1) for p in range(m-1)]
    WU=np.zeros((m,m));WV=np.zeros((len(V),)*2);iv={v:i for i,v in enumerate(V)}
    for p in U:
        for k in range(1,m+1): WU[p,m-k]+=C[k,p]*x**k
    for (p,q) in V:
        for k in range(1,m+1):
            t=(m-k,q-k)
            if t in iv: WV[iv[p,q],iv[t]]+=C[k,p]*x**k
        t=(p-1,m-1)
        if t in iv: WV[iv[p,q],iv[t]]+=x
    return WU,WV,V
def rate(m,w):
    f=lambda x:max(abs(np.linalg.eigvals(mats(m,x)[w])))
    lo,hi=0.2,1.0
    for _ in range(40):
        mid=(lo+hi)/2
        if f(mid)<1: lo=mid
        else: hi=mid
    return 1/lo
for m in range(2,7): print(m,rate(m,0),rate(m,1))
for m in range(2,7):
    A,B,V=mats(m,1.0);A2,B2,V2=mats(m+1,1.0);i2={v:i for i,v in enumerate(V2)}
    assert (A2[1:,1:]>=A).all(); J=[i2[p+1,q+1] for p,q in V]; assert (B2[np.ix_(J,J)]>=B).all()
print("shift embedding entrywise ok")
