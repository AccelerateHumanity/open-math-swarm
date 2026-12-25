import sys,time
from core import *
for n in range(2,6 if len(sys.argv)<2 else int(sys.argv[1])+1):
    t=time.time(); M=Model(n); print('B',n,'elements',len(M.elts),'covers',len(M.var),'middle orders',len(M.enum()),round(time.time()-t,1),flush=True)
