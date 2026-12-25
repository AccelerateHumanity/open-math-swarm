# solve N=5 ordinary SDP, lift the slack to the 6-point classes (average over 5-subsets) to choose starting constraints
import numpy as np, itertools as I, sys
sys.argv=['x','real']; exec(open('opt5.py').read().split('if __name__')[0])
Q=[cp.Variable((len(f),)*2,PSD=True) for f,_ in blocks]; lam=cp.Variable()
ex=o5-lam-sum(A@cp.vec(q,order='F') for A,q in zip(S,Q)); cp.Problem(cp.Maximize(lam),[ex>=0]).solve(solver=cp.CLARABEL); sl=np.maximum(ex.value,0); print(lam.value)
T5=trip(5);T6=trip(6);i6={t:i for i,t in enumerate(T6)}
lut={}
for g,s in enumerate(G5):
    for p in I.permutations(range(5)):
        r=relabel(s,5,p); c=0
        for t,x in enumerate(r): c=c*4+(0 if x==0 else T5[t].index(x-1)+1)
        lut[c]=g
codes=np.array([int(l) for l in open('/root/lab/tmp/A/j6.txt')],dtype=np.uint64)
L=np.array([(codes>>np.uint64(2*(19-t)))&np.uint64(3) for t in range(20)]).astype(np.int64)
keys=np.array(sorted(lut));vals=np.array([lut[k] for k in keys]); tot=np.zeros(len(codes)); 
for m in range(6):
    V=[x for x in range(6) if x!=m]; c=np.zeros(len(codes),dtype=np.int64)
    for t in T5: c=c*4+L[i6[tuple(V[a] for a in t)]]
    j=np.searchsorted(keys,c); assert (keys[j]==c).all(); tot+=sl[vals[j]]
np.save('/root/lab/tmp/A/slack6.npy',tot/6); np.save('/root/lab/tmp/A/ob6.npy',(L>0).sum(0)/20); print(np.sort(tot)[[10,100,1000,3000]])
