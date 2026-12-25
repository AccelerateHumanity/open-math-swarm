# beta_{m,n} and Rayleigh bounds from 1-dim and 2-symbol colour-character blocks of P(m,n)
import numpy as np, itertools
from math import cos,pi
def beta(m,n):
    b=99
    for k in range(0,m//2+1):
        c=cos(2*pi*k/m); A=np.zeros((n,n))
        for j in range(1,n+1):
            A[j-1,j-1]=j
            for l in range(1,n+1):
                if j+l>=n+1: A[j-1,l-1]-=c
        w=np.linalg.eigvalsh(A); b=min(b, w[1] if k==0 else w[0])
    return b*(1 if m==2 else 2)
def two(m,n):
    st=list(itertools.permutations(range(1,n+1),2)); ix={s:i for i,s in enumerate(st)}; best=(99,)
    for a in range(m):
      for b in range(a,m):
        if a==0==b: continue
        L=np.zeros((len(st),)*2)
        for s in st:
            for i in range(1,n+1):
                p,q=s; h=0
                if p<=i: p=i+1-p;h+=a
                if q<=i: q=i+1-q;h+=b
                L[ix[s],ix[s]]+=2; L[ix[p,q],ix[s]]-=2*cos(2*pi*h/m) if 0 else 0
                # keep complex: +1 and -1 shifts give w^h and w^-h -> 2cos
                L[ix[p,q],ix[s]]-=2*cos(2*pi*h/m)
        w=np.linalg.eigvalsh((L+L.T)/2)[0]
        if w<best[0]: best=(w,a,b)
    return (best[0]*(0.5 if m==2 else 1),)+best[1:]
if __name__=="__main__":
    for m in range(2,13):
        print(m,'beta',[round(beta(m,n),4) for n in list(range(2,12))+[15,20,40,80,160]])
        print('   two',[(round(t[0],4),t[1],t[2]) for t in (two(m,n) for n in range(2,8))])
