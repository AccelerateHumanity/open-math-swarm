from math import gcd
import sys
def bad(a,b,i,j):
    # all solutions (tb-i,(4-t)a-j), t=1..3 with x,y>=0 have gcd>1
    for t in (1,2,3):
        x=t*b-i; y=(4-t)*a-j
        if x<0 or y<0: continue
        if gcd(x,y)==1: return False
    return True
fails=[]
from collections import defaultdict
cnt=defaultdict(int)
for a in range(2,int(sys.argv[1])):
  for b in range(a+1,int(sys.argv[1])):
    if gcd(a,b)!=1: continue
    ok=[(i,j) for i in range(1,4*b) for j in range(1,4*a) if i*a+j*b<=4*a+4*b and bad(a,b,i,j)]
    if not ok: fails.append((a,b))
    for p in ok:
        if p[0]<=4 and p[1]<=4: cnt[p]+=1
print("fails",fails[:50],len(fails))
print(sorted(cnt.items(),key=lambda x:-x[1])[:20])
