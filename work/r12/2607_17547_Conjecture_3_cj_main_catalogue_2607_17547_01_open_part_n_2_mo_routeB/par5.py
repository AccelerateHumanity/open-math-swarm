import sq
from solve import *
for h in (60,61):
 t=params(h)['t']; A0=11 if h%2==0 else 10
 for tot in range(0,9):
  for AA in (1,2,3,4,5,6,8,10):
   sq.AA=AA; p=t-AA
   for a in range(0,tot+1):
    for e in range(0,tot-a+1):
     for b in range(0,tot-a-e+1):
      c=tot-a-e-b
      us={}
      for u in range(-6,12):
        for miss in range(3):
          T=solve(h,miss,set(),(A0+a,b-p,p+1+c,AA+e,u,u-1),tl=3)
          if isinstance(T,list): us.setdefault(miss,[]).append(u)
      if us: print(h,'tot',tot,'AA',AA,'size',A0+a+AA+e+b+c+1,(a,e,b,c),us,flush=True)
