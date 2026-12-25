from sympy import isprime
N=20000
A=[m for m in range(1,N) if isprime(2*m+1) and isprime(2*m**3+1)]
B=[m for m in range(1,N) if isprime(2*m+1) and isprime(2*m**4-1)]
C=[m for m in range(1,N) if isprime(2*m-1) and isprime(2*m**4-1)]
import numpy as np
def ind(L):
    v=np.zeros(N,dtype=np.int64); v[L]=1; return v
a=ind(A); b=ind(B); c=ind(C)
s2=np.convolve(a,a)[:N]; s3=np.convolve(s2,a)[:N]
bad1=[n for n in range(3,N) if s3[n]==0]
t=np.convolve(np.convolve(b,b)[:N],c)[:N]
bad2=[n for n in range(9,N) if t[n]==0]
print("A count",len(A),"bad1",bad1[:20]); print("bad2",bad2[:20]); print("min s3 tail", min(s3[1000:N]))
