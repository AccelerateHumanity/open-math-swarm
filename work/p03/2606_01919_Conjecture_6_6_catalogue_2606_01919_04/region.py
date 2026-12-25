# G_a(m,s)=[k,s-2]+q^(2a+2b+4)[k,s+2]-q^a(1-q^b)[k,s], k=m+s: for which a is it >=0?
import sys, numpy as np
from functools import lru_cache
@lru_cache(None)
def g(m,s):
    if m<0 or s<0: return np.zeros(1)
    if m==0 or s==0: return np.ones(1)
    r=np.zeros(m*s+1); x=g(m-1,s); y=g(m,s-1)
    r[:len(x)]+=x; r[m:m+len(y)]+=y
    return r
def ok(m,s,a,b):
    c=2*a+2*b+4
    L=max(m*s+a+b,(m+2)*(s-2) if s>=2 else 0,(m-2)*(s+2)+c if m>=2 else 0)+1
    r=np.zeros(L)
    if s>=2: x=g(m+2,s-2); r[:len(x)]+=x
    if m>=2: x=g(m-2,s+2); r[c:c+len(x)]+=x
    x=g(m,s); r[a:a+len(x)]-=x; r[a+b:a+b+len(x)]+=x
    return bool((r>=0).all())
if __name__=="__main__":
    b=int(sys.argv[1]);M=int(sys.argv[2])
    A=40
    for s in range(1,M+1):
        out=[]
        for m in range(0,M+1):
            v=[ok(m,s,a,b) for a in range(A)]
            # print as intervals
            iv=[];i=0
            while i<A:
                if v[i]:
                    j=i
                    while j+1<A and v[j+1]: j+=1
                    iv.append(f"{i}-{j}" if j<A-1 else f"{i}+"); i=j
                i+=1
            out.append(",".join(iv) or ".")
        print("s",s,"|"," ".join(f"{m}:{o}" for m,o in enumerate(out)))
