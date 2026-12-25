import numpy as np, math
N=10000; M=N*N
s=np.ones(M+1,dtype=bool); s[:2]=False
for p in range(2,int(M**0.5)+1):
    if s[p]: s[p*p::p]=False
pi=np.cumsum(s,dtype=np.int32)
small=s  # pi values < M
mn=10**9; ones=[]; zeros=[]; bad3=[]
for n in range(1,N+1):
    ks=np.arange(1,n)
    v=pi[ks*n]
    c=int(s[v].sum())
    if n>2: mn=min(mn,c)
    if c==0: zeros.append(n)
    if c==1: ones.append(n)
    # conj3
    ok=False
    k=1
    while k < 3*math.sqrt(n)+3:
        if k*n<=M and s[pi[k*n]]: ok=True;break
        k+=1
    if not ok: bad3.append(n)
print("zeros",zeros[:20],"ones",ones,"bad3",bad3[:20])
print([int(s[pi[np.arange(1,n)*n]].sum()) for n in range(1,30)])
