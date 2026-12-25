import itertools,math
from collections import Counter
from fs_lib import chi
from fs2 import EFS2
def grass(n):
    s=set()
    for k in range(n+1):
        for S in itertools.combinations(range(1,n+1),k):
            s.add(tuple(list(S)+[x for x in range(1,n+1) if x not in S]))
    return s
for n in (8,10,12,13):
    G=Counter(chi(w) for w in grass(n))
    print(n,float(EFS2(G)),1.5*n-math.sqrt(n)/(2*math.sqrt(math.pi))-2,flush=True)
