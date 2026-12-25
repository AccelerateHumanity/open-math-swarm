import numpy as np,sys
from bmgrp import *; from grp2 import run2
import time
rng=np.random.default_rng(5)
for n in (17,19,21,23,25,27,29,31,33,35,37,41,45,49,51,53):
    g=9;t=time.time()
    while time.time()-t<90 and g>1.119:
        be,X=run2(n,1,0,400,rng)
        if be[0]<g: g=be[0]; np.save(f"circ_{n}.npy",X[0][0,0,0]*n**.5)
    print(n,round(float(g),4),flush=True)
