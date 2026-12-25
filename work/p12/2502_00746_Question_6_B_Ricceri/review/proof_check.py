"""Finite sanity check of the inequality in sq_sum_le:
sum_{i,j} b_ij^2 <= max over sign vectors of (eps^T b delta)^2  (integer arithmetic),
using the greedy signs of the proof; also cross-checked against the exhaustive maximum."""
import itertools, random
random.seed(1)
def greedy(vs):
    s=[0]*len(vs[0]); eps=[]
    for v in vs:
        c=1 if sum(a*b for a,b in zip(v,s))>=0 else -1
        eps.append(c); s=[a+c*b for a,b in zip(s,v)]
    return eps,s
n=0
for _ in range(20000):
    m,k=random.randint(1,6),random.randint(1,6)
    b=[[random.randint(-9,9) for _ in range(k)] for _ in range(m)]
    sq=sum(x*x for r in b for x in r)
    eps,row=greedy(b)
    assert sq<=sum(x*x for x in row)
    d,val=greedy([[x] for x in row])
    assert sq<=val[0]**2 and val[0]==sum(eps[i]*b[i][j]*d[j] for i in range(m) for j in range(k))
    if n<2000:
        mx=max(sum(abs(sum(e[i]*b[i][j] for i in range(m))) for j in range(k)) for e in itertools.product((1,-1),repeat=m))
        assert sq<=val[0]**2<=mx**2
    n+=1
print("ok",n,"matrices; first 2000 also against exhaustive maximum")
