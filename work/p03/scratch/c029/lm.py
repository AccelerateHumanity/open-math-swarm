import subprocess,numpy as np,sys,os,time
n=int(sys.argv[1]); f=f"/root/lab/tmp/lm{n}.bin"
subprocess.run(f"nauty-geng -c -q {n} | /root/lab/tmp/lm > {f}",shell=True,check=True)
A=np.fromfile(f,dtype=np.int64).reshape(-1,n); print("graphs",len(A),flush=True)
h=(A.astype(np.uint64)*np.array([pow(1000003,i+1,2**64)|1 for i in range(n)],dtype=np.uint64)).sum(1)
_,ix=np.unique(h,return_index=True); ix.sort(); A=A[ix]; print("distinct polys",len(A),flush=True)
sig=np.empty((len(A),4))
for a in range(0,len(A),100000):
    B=A[a:a+100000]; M=np.zeros((len(B),n,n)); M[:,range(1,n),range(n-1)]=1; M[:,:,n-1]=-B
    c=B[:,n-1]/n   # shift by mean for conditioning not done
    w=np.linalg.eigvals(M).real; z=np.exp(2j*np.pi*w); s=z.sum(1); t=(z*z).sum(1)
    sig[a:a+100000]=np.stack([s.real,s.imag,t.real,t.imag],1)
np.save(f"/root/lab/tmp/sig{n}.npy",sig)
from collections import defaultdict
o=np.argsort(sig[:,0]); eps=3e-5; cand=0; L=[]
s0=sig[o]
for st in range(1,60):
    m=np.all(np.abs(s0[st:]-s0[:-st])<eps,axis=1); 
    for i in np.nonzero(m)[0]:
        a,b=A[o[i]],A[o[i+st]]
        if a[n-1]!=b[n-1]: L.append((ix[o[i]],ix[o[i+st]],a,b))
print("candidate pairs",len(L),flush=True)
G=[]
for i,j,a,b in L:
    ra=np.sort(np.roots([1]+list(map(float,a[::-1]))).real); rb=np.sort(np.roots([1]+list(map(float,b[::-1]))).real)
    if a[n-1]<b[n-1]: ra,rb,i,j=rb,ra,j,i   # coefficient = -2m ; more negative = more edges -> rb bigger
    G.append((i,j,ra,rb)); 
good=[g for g in G if np.all(g[3]>=g[2]-1e-3)]
print("interlacing-compatible",len(good))
for g in good[:200]: print(g[0],g[1],np.round(g[2],4),np.round(g[3],4))
