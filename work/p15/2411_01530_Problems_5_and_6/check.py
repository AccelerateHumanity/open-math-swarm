# Exhaustive check over all graphic sequences: max of sum |di-dj|^c, maximisers, and the key inequality.
import itertools, math
def graphic(d):  # nonincreasing, Erdos-Gallai
    n=len(d)
    if sum(d)%2: return False
    return all(sum(d[:k])<=k*(k-1)+sum(min(k,x) for x in d[k:]) for k in range(1,n+1))
for n in range(2,10):
    S=[d for d in itertools.combinations_with_replacement(range(n-1,-1,-1),n) if graphic(d)]
    for d in S:
        for k in range(1,n//2+1):
            assert sum(d[:k])-sum(d[n-k:])<=k*(n-k-1)
    h=n//2; A=tuple(sorted(list(range(1,n))+[h],reverse=True)); B=tuple(sorted((n-1-x for x in A),reverse=True))
    assert A in S and B in S
    for c in [1/n,.02,.1,.25,.5,.75,.9,.99,.999]:
        phi=[0.]+[k**c for k in range(1,n+1)]
        val={d:sum(phi[d[i]-d[j]] for i in range(n) for j in range(i+1,n)) for d in S}
        a=val[A]
        # the linear majorant used in the proof
        for d in S:
            ub=a+sum((phi[n-1-i]-phi[i])*(d[i]-A[i]) for i in range(n))
            assert val[d]<=ub+1e-9 and ub<=a+1e-9
        M=[d for d in S if val[d]>a-1e-9]
        assert set(M)=={A,B},(n,c,M)
    print(n,len(S),"ok: maximisers are exactly the two antiregular sequences",flush=True)
