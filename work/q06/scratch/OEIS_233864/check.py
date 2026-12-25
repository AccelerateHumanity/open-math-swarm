import numpy as np
N=2*10**6  # n up to N/2... use 2n<=N
L=2*N+10
sig=np.zeros(L,dtype=np.int64)
for d in range(1,L):
    sig[d::d]+=d
isp=np.ones(2*L,dtype=bool);isp[:2]=False
for i in range(2,int((2*L)**.5)+1):
    if isp[i]: isp[i*i::i]=False
# conj2: k in {j^2,2j^2}<2n with 2n+sig(k) prime
ks=sorted(set([j*j for j in range(1,2000)]+[2*j*j for j in range(1,2000)]))
bad2=[]
for n in range(1,N//2+1):
    t=2*n;ok=False
    for k in ks:
        if k>=t:break
        if isp[t+sig[k]]: ok=True;break
    if not ok: bad2.append(n)
print("conj2 fails",bad2[:20])
# conj1: n up to 50000, m even sigma value
M=50000
vals=np.unique(sig[1:2*M])
bad1=[]
for n in range(4,M+1):
    B=2*n-1
    v=vals[vals<B]
    if not np.any(isp[B-v]&isp[B+v]): bad1.append(n)
print("conj1 fails",bad1[:20])
