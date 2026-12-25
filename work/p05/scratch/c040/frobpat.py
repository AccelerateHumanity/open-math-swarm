from math import gcd
def rep(n,a,b):
    for y in range(n//b+1):
        r=n-b*y
        if r%a==0 and gcd(r//a,y)==1: return True
    return False
import itertools
cands={}
for A in range(-8,9):
  for B in range(-8,9):
    for C in (4,5,6):
      cands[(C,A,B)]=0
pairs=[(a,b) for a in range(3,40) for b in range(a+1,80) if gcd(a,b)==1]
for (C,A,B) in list(cands):
    ok=True
    for a,b in pairs:
        n=C*a*b+A*a+B*b
        if n<4*(a*b-a-b) or rep(n,a,b): ok=False;break
    if ok: print("universal nonrep:",C,A,B)
# fraction of pairs where 4ab-2a-2b etc nonrep
