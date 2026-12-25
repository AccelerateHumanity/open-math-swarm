import numpy as np
# test lemma: 1/((q)_{s-2}(q)_{k-s+2}) >= q^{3s/2+1}(1-q^{s/2-1})/((q)_s (q)_{k-s}) for even s>=4,k>=s, and the 1/r-specific version j=s/b
def mul(a,e):
    b=a.copy(); b[e:]-=a[:len(a)-e]; return b if e<len(a) else a
def div(a,e):
    a=a.copy()
    for i in range(e,len(a)): a[i]+=a[i-e]
    return a
import sys
bad=[]
for s in range(4,27,2):
  for k in list(range(s,s+22)):
    # exact Python ints
    M=max(8*s+60, 6*(k+2)+60)
    a=np.zeros(M,dtype=object); a[0]=1
    def shift(a,e):
        b=np.zeros(M,dtype=object); b[e:]=a[:M-e]; return b
    L=mul(mul(a,s-1),s)
    X=shift(a,3*s//2+1); 
    X=X-shift(X,s//2-1); X=mul(mul(X,k-s+1),k-s+2)
    P=L-X
    for i in range(1,s+1): P=div(P,i)
    for i in range(1,k-s+3): P=div(P,i)
    neg=[(d,int(c)) for d,c in enumerate(P) if c<0]
    if neg: bad.append((s,k)); print(s,k,neg[:8],len(neg),flush=True)
print("bad",bad)
