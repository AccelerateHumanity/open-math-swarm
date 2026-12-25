import sys; sys.argv
exec(open('dice.py').read().split('print("Q01")')[0])
from collections import defaultdict
P=list(primerange(2,32)); res=defaultdict(list); T=0
for p,q in itertools.combinations(P,2):
  for r in P:
    if r in(p,q) or p*q*r>9000: continue
    T+=1
    f=[phpq(p,q),phpq(p,r),phpq(q,r),div(up(phpq(p,q),r),phpq(p,q))]
    pw=[[np.ones(1,dtype=np.int64),g,mul(g,g)] for g in f]
    a0=mul(mul(ph(p),ph(p)),mul(ph(q),ph(q))); b0=mul(ph(r),ph(r))
    pr={}
    for bt in itertools.product(range(3),repeat=2): pr[bt]=(mul(pw[0][bt[0]],pw[1][bt[1]]),mul(pw[2][bt[0]],pw[3][bt[1]]))
    A0={k:mul(a0,v[0]) for k,v in pr.items()};B0={k:mul(b0,v[0]) for k,v in pr.items()}
    for a,b,c,d in itertools.product(range(3),repeat=4):
      if mul(B0[2-a,2-b],pr[2-c,2-d][1]).min()<0: continue
      if mul(A0[a,b],pr[c,d][1]).min()<0: continue
      res[a,b,c,d].append((p,q,r))
print(T,len(res))
for k,v in sorted(res.items()): print(k,"all" if len(v)==T else (len(v),v[:12]))
