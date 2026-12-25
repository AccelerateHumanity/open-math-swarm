import numpy as np, math
N=4*10**8
s=np.ones(N+1,dtype=bool); s[:2]=False
for i in range(2,int(N**0.5)+1):
    if s[i]: s[i*i::i]=False
P=np.nonzero(s)[0]
# p_k = P[k-1]; a(n)=P[P[n-1]-1]
m=np.searchsorted(P, len(P), side='right')  # number of n with P[n-1]<=len(P)
idx=P[:m]-1
a=P[idx].astype(np.float64)
n=np.arange(1,m+1,dtype=np.float64)
la=np.log(a)
# check (n)*log a(n+1) < (n+1) log a(n): margin = (n+1)la[n-1] - n la[n]
marg=(n[:-1]+1)*la[:-1]-n[:-1]*la[1:]
print("checked n up to",m-1,"a max",a[-1],"min margin",marg.min(),"at n",int(np.argmin(marg))+1)
# relative margin
rel=marg/la[:-1]
print("min margin / log a(n)", rel.min(), int(np.argmin(rel))+1)
