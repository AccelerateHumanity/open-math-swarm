import numpy as np, bisect
M=16000
L=M*M+1
s=np.ones(L,dtype=np.bool_); s[:2]=False
for p in range(2,int(L**0.5)+1):
    if s[p]: s[p*p::p]=False
# pi at squares: cumulative count in chunks
sq=np.arange(M+1,dtype=np.int64)**2
cs=np.cumsum(s,dtype=np.int32)
pim=cs[:M+1]; pisq=cs[sq]
del cs
isp=lambda k: k>1 and s[k]
good=[m for m in range(1,M+1) if isp(int(pim[m])) and isp(int(pisq[m]))]
print("good count",len(good), good[:20])
N=M//2; bad=[]
for n in range(9,N+1):
    i=bisect.bisect_right(good,n)
    if i>=len(good) or good[i]>=2*n: bad.append(n)
print("failures 9..%d:"%N,bad)
# min a(n)/n
import collections
