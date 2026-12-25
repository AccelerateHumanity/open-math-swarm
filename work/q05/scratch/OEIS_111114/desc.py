import numpy as np
N=10**7
M=int(N*(np.log(N)+np.log(np.log(N))))+100
s=np.ones(M+1,bool);s[:2]=False
for i in range(2,int(M**.5)+1):
    if s[i]: s[i*i::i]=False
P=np.nonzero(s)[0]          # P[k]=nth prime k (0-indexed)
pi=np.cumsum(s[:N+2])
n=np.arange(2,N+1)
a=P[n-1]//pi[n]
d=np.nonzero(a[:-1]>a[1:])[0]+2
print(len(d), d[:30], d[-10:])
print("all n+1 prime:", bool(s[d+1].all()))
# count of distinct values k where floor dips
