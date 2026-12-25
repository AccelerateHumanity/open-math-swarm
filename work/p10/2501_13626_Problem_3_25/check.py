# Independent numerical sanity check of the counterexample (not part of the proof).
from fractions import Fraction as F
from math import log2
J=10; K=2**J
lg=lambda k:k.bit_length()-1
b=[0]+[k if k>=2 and k&(k-1)==0 else 2 for k in range(1,K+1)]
A=[1]
for k in range(1,K+1): A.append(A[-1]*b[k])
d=sorted({r*A[k] for k in range(K) for r in range(1,b[k+1])})
pos={v:i for i,v in enumerate(d)}
n=[pos[A[k]] for k in range(K)]
assert all(n[k+1]-n[k]==b[k+1]-1 and k<=n[k]<=3*k for k in range(K-1))
print("block density at n_k, k=2^j:",[round((n[2**j]-n[2**j-1])/n[2**j],3) for j in range(1,J)])
deep=lambda k:k>=1 and 2**lg(k)+lg(k)<=k
def bad(S,eps,N):
    L=A[K]; X=sum(L//A[k] for k in S)     # x = X / L
    e=eps.numerator*L; q=eps.denominator; c=0
    for i in range(N):
        t=d[i]*X%L; c+= min(t,L-t)*q>=e
    return c
Y=[k for k in range(1,K+1) if deep(k) and k%2]
X1=[2**j+j for j in range(1,J)]
for j in range(4,J):
    N=n[2**j]
    print("N=",N," Y: density(||d_n Y||>=1/4) =",round(bad(Y,F(1,4),N)/N,3),
          "  X: density(||d_n X||>=1/16) =",round(bad(X1,F(1,16),N)/N,3))
