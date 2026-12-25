import numpy as np
N=10**9
s=np.ones(N//2,dtype=bool); s[0]=False  # index i -> 2i+1
for i in range(1,int(N**0.5)//2+1):
    if s[i]:
        p=2*i+1; s[p*p//2::p]=False
odd=(2*np.nonzero(s)[0]+1)
p=np.concatenate(([2],odd)).astype(np.float64)
del s
n=np.arange(1,len(p))  # a(n)=p[n-1]
ll=np.log(np.log(p))
d=ll[1:]-ll[:-1]
m=d*n  # need m<1
k=np.argmax(m)
print(len(p),"max ratio",m[k],"at n",n[k],p[k],p[k+1])
idx=np.argsort(-m)[:8]
for j in idx: print(n[j],int(p[j]),int(p[j+1]),m[j])
big=n>1000
k2=np.argmax(np.where(big,m,0)); print("n>1000 max",m[k2],n[k2],int(p[k2]),int(p[k2+1]))
