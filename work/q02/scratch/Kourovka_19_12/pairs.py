# exact check of the PSL3 lemma for prime q: products of nonidentity D, C (nonregular x nonregular) hit all traces s
import itertools,sys
import numpy as np
for q in (5,7,11,13):
  for m in range(1,q):
    for r in range(1,q):
      S=set()
      for s in range(q):
        I=np.eye(3,dtype=int)
        c=I+np.outer([1,0,0],[r-1,1,0]); d=I+np.outer([0,1,0],[s,m-1,1])
        g=c@d%q; tr=int(np.trace(g))%q; det=round(np.linalg.det(g))%q
        e2=(g[0,0]*g[1,1]-g[0,1]*g[1,0]+g[0,0]*g[2,2]-g[0,2]*g[2,0]+g[1,1]*g[2,2]-g[1,2]*g[2,1])%q
        assert det==m*r%q and (1-tr+e2-det)%q==0
        S.add(tr)
      assert len(S)==q
print("ok")
