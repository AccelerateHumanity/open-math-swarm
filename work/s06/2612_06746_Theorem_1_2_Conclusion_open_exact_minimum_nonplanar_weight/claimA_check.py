# Exhaustive check of Claim A for q=5 (prime): words s = x^{q-1} + h, deg h <= q-2,
# have weight q (exactly the line words) or >= 2q.
import itertools, numpy as np
q=5
pts=[(x,y) for x in range(q) for y in range(q)]
mons=[(i,j) for i in range(q) for j in range(q) if i+j<=q-2]
V=np.array([[pow(x,i,q)*pow(y,j,q)%q for (i,j) in mons] for (x,y) in pts])  # 25 x 10
base=np.array([pow(x,q-1,q) for (x,y) in pts])
from collections import Counter
cnt=Counter()
n=len(mons)
# enumerate all coefficient vectors in chunks
allc=np.array(list(itertools.product(range(q),repeat=n)),dtype=np.int64)
for st in range(0,len(allc),200000):
    C=allc[st:st+200000]
    vals=(C@V.T+base)%q
    w=(vals!=0).sum(1)
    cnt.update(w.tolist())
print(sorted(cnt.items()))
