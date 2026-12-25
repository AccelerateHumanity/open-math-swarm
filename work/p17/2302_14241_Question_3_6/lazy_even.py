"""Search a 4-cycle (path a-b-c, a and c joined to h by weight w, loop W at h) for lazy chains with t=(2,2)."""
from verify import *
for w in (3,5,6,7,8,10,14):
    for W in (300,500,1000,1500,2000,3000,5000,10000):
        a,b=compare(cyc(3,w,W),(2,2),4,True)
        if a<b: print(w,W,a,b,float(b/a))
