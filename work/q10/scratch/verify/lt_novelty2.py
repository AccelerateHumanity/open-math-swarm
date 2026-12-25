# how many distinct row lengths can a diagram covered by Theorem 1 have?
import itertools,random,time
from collections import Counter
def cds(r,w):
    p=len(r);R=[0];W=[0]
    for x in r:R.append(R[-1]+x)
    for x in w:W.append(W[-1]+x)
    pts=[(R[i]+W[j],sum(r[a]*sum(w[b] for b in range(j,p-a)) for a in range(i,p))) for i in range(p+1) for j in range(p+1)]
    D=max(R[p],W[p]);S=[min(k*d+t for d,t in pts) for k in range(D+1)]
    return [S[k+1]-S[k] for k in range(D)]
def runs(d):
    c=1;s=d[0]
    for x in d:
        if s-x>1:c+=1;s=x
    return c
for p,M in ((3,4),(4,3),(5,2),(6,2)):
    C=Counter(runs(cds(x[:p],x[p:])) for x in itertools.product(range(1,M+1),repeat=2*p));print("exh",p,M,sorted(C.items()),flush=True)
random.seed(1)
for p in (4,5,6,7):
    C=Counter();t=time.time()
    while time.time()-t<25:
        x=[random.randint(1,random.choice([1,2,5,15])) for _ in range(2*p)];C[runs(cds(x[:p],x[p:]))]+=1
    print("rand",p,sorted(C.items()),flush=True)
