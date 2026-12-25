from solve import *
for h in (60,61):
  for pat in [(20,4,5,4),(22,6,7,6),(26,10,11,10)]:
    res=[]
    for u in range(-14,16):
        for miss in range(3):
          T=solve(h,miss,set(),(*pat,u,u+1),tl=8)
          if isinstance(T,list): res.append((u,miss))
          elif T=='to': res.append((u,miss,'to'))
    print(h,pat,res,flush=True)
