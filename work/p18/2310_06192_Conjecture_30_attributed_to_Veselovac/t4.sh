(timeout 560 python3 - > /root/lab/tmp/h6.txt 2>&1 <<'P'
import time
from bp import *
for c in range(12): setP(4,c,range(c+1,10)); setP(5,c,range(c+1,16))
C[(4,0)].discard(10)
for d in (21,25,30,34,38,40,42):
    for l in (0,1,d//3,d//2):
        t=time.time();x=auto(6,l,d,tl=40);print(6,d,l,bool(x),round(time.time()-t),flush=True)
P
) &
timeout 560 python3 bp.py 5 15 23 3 > /root/lab/tmp/h5.txt 2>&1
wait
