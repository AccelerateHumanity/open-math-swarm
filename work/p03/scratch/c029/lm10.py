import subprocess,numpy as np,time
n=10
P=subprocess.Popen(f"nauty-geng -c -q {n} | /root/lab/tmp/lm",shell=True,stdout=subprocess.PIPE)
S=[];T=[];t0=time.time()
while True:
    b=P.stdout.read(80*100000)
    if not b: break
    B=np.frombuffer(b,dtype=np.int64).reshape(-1,n)
    M=np.zeros((len(B),n,n)); M[:,range(1,n),range(n-1)]=1; M[:,:,n-1]=-B
    w=np.linalg.eigvals(M).real; s=np.exp(2j*np.pi*w).sum(1); S.append(s); T.append((-B[:,n-1]//2).astype(np.int8))
s=np.concatenate(S);t=np.concatenate(T);print(len(s),time.time()-t0,flush=True)
# collapse duplicates to rounded grid, compare within eps
o=np.argsort(s.real);a=s.real[o];b=s.imag[o];t=t[o];eps=2e-5;L=[]
st=1
while st<4000:
    m=(a[st:]-a[:-st])<eps
    if not m.any(): break
    q=m&(np.abs(b[st:]-b[:-st])<eps)&(t[st:]!=t[:-st])
    for i in np.nonzero(q)[0]: L.append((int(o[i]),int(o[i+st]),int(t[i]),int(t[i+st]),float(a[i]),float(b[i])))
    st+=1
print("max stride",st,"candidate pairs",len(L)); print(L[:300])
import json; json.dump(L,open("/root/lab/tmp/lm10.json","w"))
