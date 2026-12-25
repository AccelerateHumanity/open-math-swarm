# exact big ints via Kronecker substitution-free lists. Tests:
# (A) local lemma up to its full necessary degree; (B) stronger: [k,s-2]/(1-q^m) >= q^{3m+4}[k,s] ; (C) [k,s-2]/(1-q)>=...(1-q^m)
import numpy as np
def gauss_table(K):
    G={}
    for k in range(K+1):
        for s in range(k+1):
            if s==0 or s==k: G[k,s]=np.array([1],dtype=object); continue
            a=G[k-1,s-1]; b=G[k-1,s]; L=s*(k-s)+1  # [k,s]=[k-1,s-1]+q^s[k-1,s]
            c=np.zeros(L,dtype=object); c[:len(a)]+=a; c[s:s+len(b)]+=b; G[k,s]=c
    return G
K=44; G=gauss_table(K)
badA=[];badB=[];badC=[]
for k in range(4,K+1):
  for s in range(4,k+1,2):
    m=s//2-1; e=3*m+4
    a=G[k,s-2]; b=G[k,s]; L=max(len(a),len(b)+e+m)
    x=np.zeros(L,dtype=object); x[:len(a)]+=a; x[e:e+len(b)]-=b; x[e+m:e+m+len(b)]+=b
    y=x.copy()
    for i in range(m,L): y[i]+=y[i-m]
    # y = a/(1-q^m) - q^e b, trailing periodic part
    if min(y)<0: badB.append((k,s))
    z=np.cumsum(x)
    if min(z)<0: badC.append((k,s))
print("B",len(badB),badB[:40]); print("C",len(badC),badC[:40])
