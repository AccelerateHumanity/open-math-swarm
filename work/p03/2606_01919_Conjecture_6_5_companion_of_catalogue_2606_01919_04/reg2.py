# F(m,s,a,b)=[k,s-2]+q^(2a+2b+4)[k,s+2]-w q^a(1-q^b)[k,s], k=m+s; set of a with F>=0
import sys, numpy as np
from functools import lru_cache
@lru_cache(None)
def g(m,s):
    if m<0 or s<0: return np.zeros(1,dtype=object)
    if m==0 or s==0: return np.ones(1,dtype=object)
    r=np.zeros(m*s+1,dtype=object); x=g(m-1,s); y=g(m,s-1)
    r[:len(x)]+=x; r[m:m+len(y)]+=y
    return r
def F(m,s,a,b,w=2):
    c=2*a+2*b+4
    L=max(m*s+a+b,(m+2)*(s-2) if s>=2 else 0,(m-2)*(s+2)+c if m>=2 else 0)+1
    r=np.zeros(L,dtype=object)
    if s>=2: x=g(m+2,s-2); r[:len(x)]+=x
    if m>=2: x=g(m-2,s+2); r[c:c+len(x)]+=x
    x=g(m,s); r[a:a+len(x)]-=w*x; r[a+b:a+b+len(x)]+=w*x
    return r
def ok(m,s,a,b,w=2): return bool((F(m,s,a,b,w)>=0).all())
def ivs(v):
    iv=[];i=0;A=len(v)
    while i<A:
        if v[i]:
            j=i
            while j+1<A and v[j+1]: j+=1
            iv.append(f"{i}-{j}" if j<A-1 else f"{i}+"); i=j
        i+=1
    return ",".join(iv) or "."
if __name__=="__main__":
    b=int(sys.argv[1]);S=int(sys.argv[2]);M=int(sys.argv[3]);A=int(sys.argv[4]);w=int(sys.argv[5]) if len(sys.argv)>5 else 2
    for s in range(1,S+1):
        print("s",s,"|"," ".join(f"{m}:{ivs([ok(m,s,a,b,w) for a in range(A)])}" for m in range(M+1)),flush=True)
