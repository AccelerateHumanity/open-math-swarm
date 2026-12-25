import numpy as np, sys
N=int(sys.argv[1])
M=N*N+N*N+10
sv=np.ones(M+1,dtype=bool); sv[:2]=False
for i in range(2,int(M**.5)+1):
    if sv[i]: sv[i*i::i]=False
pi=np.cumsum(sv,dtype=np.int32)
ones=[];fails={1:[],3:[],4:[],5:[]}
for n in range(2,N+1):
    ks=np.arange(1,n,dtype=np.int32)
    p=pi[ks*n]; P=pi[n*n]; s=n*n
    a=int(sv[s-p].sum())
    if a==0: fails[1].append(n)
    if a==1: ones.append(n)
    if n>6 and not sv[s+p-1].any(): fails[3].append(n)
    if n>2 and not sv[P-p].any(): fails[4].append(n)
    if not sv[P+p-1].any(): fails[5].append(n)
print(ones,fails)
