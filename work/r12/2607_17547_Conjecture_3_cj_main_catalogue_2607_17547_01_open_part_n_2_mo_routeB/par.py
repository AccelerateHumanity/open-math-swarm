from solve import *
import itertools
best={}
for h in (40,41):
  for miss in range(3):
    found=False;t=time.time()
    A0=params(h)['p']+(h%2==0 and 0)+1
    A0=15 if h%2==0 else 12
    if h%2==0: A0=11  # rows 11..13 are ordinary
    for tot in range(0,24):
      for A in range(A0,A0+tot+1):
        for B in range(0,tot-(A-A0)+1):
          for C in range(1,tot-(A-A0)-B+2):
            E=tot-(A-A0)-B-(C-1)
            if h%2==0 and A<15: continue
            for u in range(-6,20):
              for v in (u-3,u-1,u+1,u+3):
                T=solve(h,miss,set(),(A,B,C,E,u,v),tl=20)
                if isinstance(T,list):
                    print(h,miss,tot,(A,B,C,E,u,v),T,round(time.time()-t),flush=True); found=True;break
              if found:break
            if found:break
          if found:break
        if found:break
      if found:break
    if not found: print(h,miss,'none',flush=True)
