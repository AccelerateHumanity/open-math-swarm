# Scan of all partitions of rank >= 2: eigenvalue test in d variables (floating point), with the pipeline of ../scratch/c032/imm.py
import sys; sys.path.insert(0,__file__.rsplit('/',1)[0]+'/../scratch/c032')
from imm import *
for d in range(4,int(sys.argv[1])+1):
    c=0
    for lam in partitions(d):
        k=sum(1 for i,x in enumerate(lam) if x>i)
        if k<2: continue
        for nu in partitions(k):
            f,_,_=giam_imm(lam,nu); c+=1
            ok,w=lorentz(f,d)
            if not ok: print("FAIL",lam,nu,w[0],w[1],flush=True)
    print("d",d,"cases",c,flush=True)
