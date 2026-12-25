# U_k,H_k nonnegativity for k up to K, and which neighbour terms suffice
import numpy as np
from sympy import factorint
def gb(k,s):
    s=min(s,k-s); L=s*(k-s)+1; M=s*k+s*s+5
    x=np.zeros(L,dtype=object); x[0]=1
    for i in range(1,s+1):
        e=k-s+i
        if e<L: y=x.copy(); y[e:]-=x[:L-e]; x=y
        for r in range(min(i,L)): x[r::i]=np.cumsum(x[r::i])
    return x
def add(P,p,sh,c): 
    if c>0: P[sh:sh+len(p)]+=p
    else: P[sh:sh+len(p)]-=p
badU=[];badH=[]
for k in list(range(1,72))+[100,151,160]:
    L=k*(k+2)+10
    U=np.zeros(L,dtype=object);H=U.copy();g={}
    G=lambda s:g.setdefault(s,gb(k,s)) if s not in g else g[s]
    for l in range(1,k//2+1): p=G(2*l); add(U,p,2*l*(l+1),1); add(H,p,2*l*(l+1),1)
    for l in range(1,k//3+1): add(U,G(3*l),l*(9*l+5)//2,-(-1)**l)
    for l in range(1,k//4+1): add(H,G(4*l),l*(8*l+3),-1)
    if min(U)<0: badU.append(k)
    if min(H)<0: badH.append(k)
print("neg U",badU,"neg H",badH)
