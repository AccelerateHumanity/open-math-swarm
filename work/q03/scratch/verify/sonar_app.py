p=887;m=891
f=[(x*x+1)%p for x in range(-1,p+2)];f[1]+=p;f[p+2]+=p
for g in (f,f[::-1]):
    n=len(g);D=[{g[i+h]-g[i] for i in range(n-h)} for h in range(n)]
    print(n,[v for v in range(max(g)-m+1,min(g)+m) if all(v-g[n-h] not in D[h] for h in range(1,n))])
# lag-p obstruction: 0/1 lifts at length p+4 for small p, exhaustive
from itertools import product
for p in (3,5,7):
  for a in range(1,p):
    for b in range(p):
      for n in (p+3,p+4):
        ok=0
        for l in product((0,1),repeat=n):
            F=[(a*x*x+b*x)%p+p*l[x] for x in range(n)]
            if all(len({F[i+h]-F[i] for i in range(n-h)})==n-h for h in range(1,n)): ok=1;break
        if n==p+4: assert not ok
print("no p+4 lifts")
