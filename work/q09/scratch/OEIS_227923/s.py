import numpy as np
N=200000
M=12*N+10
s=np.ones(M,bool);s[:2]=False
for i in range(2,int(M**.5)+1):
    if s[i]: s[i*i::i]=False
x=np.arange(N+1)
A=np.zeros(N+1,bool);A[1:]=s[6*x[1:]-1]&s[12*x[1:]-1]
def B(o1,o2):
    b=np.zeros(N+1,bool);b[1:]=s[6*x[1:]+o1]&s[6*x[1:]+o2];return b
ax=np.nonzero(A)[0]
for name,b,strict in [("c1",B(-1,1),False),("c2",B(-1,1),True),("c3",B(1,5),False),("c4",B(-1,5),False)]:
    by=np.nonzero(b)[0]
    cover=np.zeros(N+1,bool)
    # check per n via convolution-like brute over small ax
    bad=[]
    for n in range(2,N+1):
        ok=False
        for xx in ax:
            if xx>=n: break
            y=n-xx
            if b[y] and (not strict or (xx>1 and y>1 and xx!=y)):
                ok=True;break
        if not ok: bad.append(n)
    print(name,bad[:20],len(bad))
