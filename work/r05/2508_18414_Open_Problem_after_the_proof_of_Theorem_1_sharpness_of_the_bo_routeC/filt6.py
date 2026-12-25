from enum_lp import *
import time
L=np.fromfile('/root/lab/tmp/leaves6c.bin',dtype=np.uint64).reshape(-1,3)
print('classes before LP',len(np.unique(L[:,2])),flush=True)
ots=pickle.load(open('/root/lab/tmp/ot6.pkl','rb')); T=list(itertools.combinations(range(6),3))
ok={};bad=0;t0=time.time()
order=np.lexsort((L[:,0],L[:,1])); L=L[order]
cur=-1
for h,o,c in L.tolist():
    if c in ok: continue
    if o!=cur: m=M(6,ots[o]);cur=o; print(o,len(ok),bad,time.time()-t0,flush=True)
    for a,t in enumerate(T):
        d=(h>>(2*a))&3; m.set(a,-1 if d==0 else t[d-1])
    if m.feas(): ok[c]=1
    else: bad+=1
print('classes after LP',len(ok),'failed leaves',bad)
R=[tuple(-1 if (c>>(2*a))&3==0 else t[((c>>(2*a))&3)-1] for a,t in enumerate(T)) for c in ok]
pickle.dump(R,open('/root/lab/tmp/pat6.pkl','wb'))
