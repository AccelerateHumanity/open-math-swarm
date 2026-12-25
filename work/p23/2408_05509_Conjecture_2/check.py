# Exhaustive check over F_p for small k: hypothesis det(M+P)=0 for all P implies
# (a) some P has rank(M+P)=k-1, (b) Me=-e or M^T e=-e, (c) sum = -k.
import itertools, sys
def rank(A,p):
    A=[r[:] for r in A]; n=len(A); m=len(A[0]); r=0
    for c in range(m):
        piv=next((i for i in range(r,n) if A[i][c]%p),None)
        if piv is None: continue
        A[r],A[piv]=A[piv],A[r]; inv=pow(A[r][c],p-2,p)
        A[r]=[x*inv%p for x in A[r]]
        for i in range(n):
            if i!=r and A[i][c]%p:
                f=A[i][c]; A[i]=[(x-f*y)%p for x,y in zip(A[i],A[r])]
        r+=1
    return r
for p,k in [(2,2),(2,3),(2,4),(3,2),(3,3),(5,2),(5,3) ][:int(sys.argv[1]) if len(sys.argv)>1 else 99]:
    perms=list(itertools.permutations(range(k))); cnt=0
    for ent in itertools.product(range(p),repeat=k*k):
        M=[list(ent[i*k:(i+1)*k]) for i in range(k)]
        ranks=[]
        ok=True
        for s in perms:
            B=[[(M[i][j]+(1 if s[j]==i else 0))%p for j in range(k)] for i in range(k)]
            r=rank(B,p)
            if r==k: ok=False;break
            ranks.append(r)
        if not ok: continue
        cnt+=1
        assert max(ranks)==k-1
        rows=all((sum(M[i])+1)%p==0 for i in range(k)); cols=all((sum(M[i][j] for i in range(k))+1)%p==0 for j in range(k))
        assert rows or cols
        assert (sum(ent)+k)%p==0
    print(p,k,cnt,"ok")
