# numerical check of the cell claim: N depends only on (signs, lens/central, chamber)
import numpy as np, itertools, math
from collections import defaultdict
from samples import V,IP
w=np.exp(2j*np.pi*np.arange(3)/3)/math.sqrt(3); Va=np.array(V)
I=np.array([(a,b,c,d) for (a,b),(c,d) in IP])
def N(th,sg):
    p=sum(sg[i]*np.exp(1j*th[i])*w[Va[:,i]] for i in range(3))
    A,B,C,D=(p[I[:,k]] for k in range(4)); cr=lambda p,q,r:((q-p).conj()*(r-p)).imag
    return ((cr(A,B,C)*cr(A,B,D)<0)&(cr(C,D,A)*cr(C,D,B)<0))
rng=np.random.default_rng(5);seen=defaultdict(set)
for _ in range(20000):
    a,b=sorted(rng.random(2)*math.pi/3); g=(a,b-a,math.pi/3-b)
    S=math.sqrt(3)/2; s=[math.sin(x) for x in g]
    cell=(tuple(int(x) for x in np.argsort(g)),tuple(s[i]+s[(i+1)%3]>S for i in range(3)))
    sg=[1,*[int(x) for x in rng.choice([-1,1],2)]]
    v=N((0,a,b),sg); seen[(cell,tuple(sg))].add((int(v.sum()),hash(v.tobytes())))
print(len(seen),'cells; each has one crossing pattern:',all(len(v)==1 for v in seen.values()))
from collections import Counter
print(Counter((any(k[0][1]),next(iter(v))[0]) for k,v in seen.items()))
