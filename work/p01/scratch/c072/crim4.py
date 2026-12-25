# value statistics: by parity of (rows+cols) and by distance from alternating boundary word; S_n minus 3 lines
from crim import *
from collections import Counter
def S(n): return tuple(range(n,0,-1))
def dr(l,i): return l[:i]+l[i+1:]
def dc(l,j): return tuple(y for y in (x-(x>=j) for x in l) if y)
for n in (10,11,12):
    lev={S(n)}; 
    for d in range(1,6):
        lev={m for l in lev for m in opts(l) if len(m)+m[0]==2*n-d}  # interior deletions only
        print('n',n,'depth',d,sorted(Counter(g(m) for m in lev).items()),flush=True)
def parts(n,mx=None):
    if mx is None: mx=n
    if n==0: yield (); return
    for i in range(min(n,mx),0,-1):
        for r in parts(n-i,i): yield (i,)+r
C={0:Counter(),1:Counter()}
for n in range(1,33):
    for l in parts(n): C[(len(l)+l[0])%2][g(l)]+=1
print('all partitions n<=32 by parity of rows+cols',{k:sorted(v.items()) for k,v in C.items()})
