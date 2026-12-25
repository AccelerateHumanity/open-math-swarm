# T_s = q^{s(s+2)/2}/((q)_s(q)_{k-s}); loss_{s,j}= q^{s(s+1)/2+j}(1-q^{s/2-j})/((q)_s(q)_{k-s})
# (L1) s=0 mod 4: 2*loss_{s,s/4} <= T_{s-2}+T_{s+2};  (L2) even s>=6: loss_{s,1} <= T_{s-2}+T_{s+2}
# all divided by q^{s(s-2)/2}; common denominator (q)_{s+2}(q)_{k-s+2}
import numpy as np, sys
def prod(fs,sh,c,M):
    x=np.zeros(M,dtype=object)
    if sh<M: x[sh]=c
    for f in fs:
        if f<M:
            y=x.copy(); y[f:]-=x[:M-f]; x=y
    return x
def check(s,n,j,mult,M):
    base=s*(s-2)//2
    x=prod([s-1,s,s+1,s+2],0,1,M)
    if n>=2: x=x+prod([n-1,n,n+1,n+2],(s+2)*(s+4)//2-base,1,M)
    x=x-prod([s//2-j,s+1,s+2,n+1,n+2],s*(s+1)//2+j-base,mult,M)
    for i in list(range(1,s+3))+list(range(1,n+3)):
        for r in range(min(i,M)): x[r::i]=np.cumsum(x[r::i])
    neg=np.nonzero(x<0)[0]
    return neg[:3].tolist()+[len(neg)] if len(neg) else None
M=int(sys.argv[1]); N=[int(v) for v in sys.argv[2].split(',')]
for s in [4,6,8,10,12,14,16,20,24]:
    for n in N:
        if s%4==0:
            g=check(s,n,s//4,2,M)
            if g: print("L1 fails",s,n,g,flush=True)
        if s>=6:
            g=check(s,n,1,1,M)
            if g: print("L2 fails",s,n,g,flush=True)
print("done")
