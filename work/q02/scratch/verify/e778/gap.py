import re
src=open('ranges_check.py').read()
exec(src.split('bad=0')[0])
r,g,t=Q(14,5),Q(100),Q(2000)
lo=7809078586636081764916321107255489540450242126658719729854038671361; hi=7809078620475638618248985349726147004519135682809574578417544316728
print('gap n:',hi-lo+1,'A at N(300), k=300:',A(hi,300,r,g),'final size from lo:',float(final(lo,300,r,g,t)))
