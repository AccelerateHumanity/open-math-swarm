import sq
from solve import *
for AA in (4,8,12):
 sq.AA=AA
 print(AA,all(check(h)[0] and check(h)[3] and check(h)[1]==1 for h in range(14,30)))
 for h in (60,61):
  for pat in [(18,14,14,16)]:
    res=[]
    for u in range(-6,12):
        for miss in range(3):
          T=solve(h,miss,set(),(*pat,u,u-1),tl=6)
          if isinstance(T,list): res.append((u,miss))
          elif T=='to': res.append((u,miss,'to'))
    print(AA,h,pat,res,flush=True)
