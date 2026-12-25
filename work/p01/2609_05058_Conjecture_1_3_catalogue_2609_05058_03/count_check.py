# Brute-force check over F_q (q=3,5) of the counting bound used in Step 2:
# for symmetric C (n x n) of rank p, #{Y in F_q^{r x n}: Y C Y^T = 0}
#   <= sum_{k} binom(r,k) 2^k q^{rn - f(k)},  f(k)=(r-k)(p-k)+k(k+1)/2,  0<=k<=min(r,p//2)
import itertools, numpy as np, random
from math import comb
def rank_mod(M,q):
    M=[list(map(lambda x:x%q,row)) for row in M]; rk=0; rows=len(M); cols=len(M[0]) if rows else 0
    for c in range(cols):
        piv=None
        for i in range(rk,rows):
            if M[i][c]%q: piv=i;break
        if piv is None: continue
        M[rk],M[piv]=M[piv],M[rk]; inv=pow(M[rk][c],q-2,q)
        M[rk]=[x*inv%q for x in M[rk]]
        for i in range(rows):
            if i!=rk and M[i][c]:
                t=M[i][c]; M[i]=[(a-t*b)%q for a,b in zip(M[i],M[rk])]
        rk+=1
    return rk
worst=0
for (q,n,r) in [(3,3,1),(3,3,2),(3,4,1),(3,4,2),(5,3,2),(3,4,3),(5,4,2)]:
    vecs=list(itertools.product(range(q),repeat=n))
    tried=set()
    for trial in range(40):
        C=np.zeros((n,n),dtype=int)
        for i in range(n):
            for j in range(i,n):
                C[i,j]=C[j,i]=random.randrange(q) if (i!=j or random.random()<0.5) else 0
        p=rank_mod(C.tolist(),q)
        if p==0: continue
        # vC for all vectors
        cnt=0
        for Y in itertools.product(vecs,repeat=r):
            Ya=np.array(Y)
            if not ((Ya@C@Ya.T)%q).any(): cnt+=1
        bound=sum(comb(r,k)*2**k*q**(r*n-((r-k)*(p-k)+k*(k+1)//2)) for k in range(0,min(r,p//2)+1))
        assert cnt<=bound,(q,n,r,C,cnt,bound)
        worst=max(worst,cnt/bound)
    print(q,n,r,"ok")
print("max ratio",worst)
