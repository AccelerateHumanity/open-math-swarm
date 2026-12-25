"""Independent check: certificates.txt has, for v=47,49,59 and all a,b,c>=1 with a+b+c=v-1,
a line 'v a b c p0 ... p_{v-1}' where p is a Hamiltonian path of K_v with lengths {1^a,6^b,18^c}."""
import os
from collections import Counter
seen=set()
for line in open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'certificates.txt')):
    v,a,b,c,*p=map(int,line.split())
    assert sorted(p)==list(range(v))
    L=Counter(min(abs(x-y),v-abs(x-y)) for x,y in zip(p,p[1:]))
    assert L==Counter({1:a,6:b,18:c}) and min(a,b,c)>=1
    seen.add((v,a,b,c))
want={(v,v-1-b-c,b,c) for v in (47,49,59) for b in range(1,v) for c in range(1,v-1-b)}
assert seen==want
print('all',len(seen),'multisets verified')
