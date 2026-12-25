# 2606.01919 Conj 6.5 (H_k) and 6.6 (U_k): polynomial-level local inequality 2*loss_s <= N_{s-2}+N_{s+2}
import numpy as np
exec(open('/home/user/open-math-swarm/work/p03/scratch/c065/uh.py').read().split("badU=[]")[0])
for k in list(range(19,61))+[80]:
    L=k*(k+2)+10; g={s:gb(k,s) for s in range(0,k+1,2)}; out={}
    for name,b,start in (("H",4,4),("U",3,6)):
        bad=[]
        for s in range(start,k+1,start):
            Q=np.zeros(L,dtype=object); add(Q,g[s-2],(s-2)*s//2,1)
            if s+2<=k: add(Q,g[s+2],(s+2)*(s+4)//2,1)
            for _ in range(2): add(Q,g[s],s*(s+1)//2+s//b,-1); add(Q,g[s],s*(s+2)//2,1)
            ng=[(i,int(x)) for i,x in enumerate(Q) if x<0]
            if ng: bad.append((s,ng[:9]))
        out[name]=bad
    print(k,out,flush=True)
