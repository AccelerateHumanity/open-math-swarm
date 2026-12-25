import numpy as np
def splits(s,t,r):
    a=s-1;b=r-1
    # p=(x-a)(x^2-bx-rt)-s r x
    rs=np.roots([1,-(a+b),a*b-r*t-s*r,a*r*t]).real.round().astype(int)
    f=lambda x:(x-a)*(x*x-b*x-r*t)-s*r*x
    return all(f(int(x))==0 for x in rs) and rs.sum()==a+b
L=[(s,t,r) for s in range(2,61) for t in range(1,61) for r in range(1,61) if splits(s,t,r)]
print(len(L),L[:60]); print((7,5,6) in L)
from itertools import permutations
print([p for p in permutations((7,5,6)) if splits(*p)])
from collections import Counter
print(Counter(s for s,t,r in L).most_common(12)); print(Counter(r for s,t,r in L).most_common(12))
