from solve import *
for h in (40,41):
  for miss in range(3):
    for pat in [(20,4,5,4),(22,6,7,6)]:
      res=[]
      for u in range(-6,16):
        for v in range(u-9,u+10,2):
          t=time.time()
          T=solve(h,miss,set(),(*pat,u,v),tl=10)
          if isinstance(T,list): res.append((u,v))
          elif T=='to': res.append((u,v,'to'))
      print(h,miss,pat,res,flush=True)
