# constants of the write-up, plus independent check of the recurrence identity for n<=2e6
import numba as nb, numpy as np
@nb.njit
def gen(N):
    a=np.zeros(N+1,np.uint16)
    for n in range(N):
        i=int(a[n]); 
        if i>n: return a[:1]
        q=int(a[i]); j=n-q*q
        if j<0: return a[:1]
        a[n+1]=a[j]+1
    return a
@nb.njit
def S(a,K):
    s=0
    for k in range(K+1): s+=int(a[k])**2
    return s
@nb.njit
def scan(a,N,X):
    # exact integer checks: 100 a^2 <= 130 n for n>=X ; min and max of a^2/n beyond 1024
    bad=0; lo=9.; hi=0.
    for n in range(1025,N+1):
        v=int(a[n])**2
        if n>=X and 100*v>130*n: bad+=1
        r=v/n
        if r<lo: lo=r
        if r>hi: hi=r
    return bad,lo,hi
N=1300000000;X0=3578272
a=gen(N);assert len(a)==N+1
print("a(20..30)",a[:31])
print("scan (bad, min, max)",scan(a,N,X0))
for K in(1024,X0,N):s=S(a,K);print(K,s,s/K**2,K*K/s)
M=2000000;P=np.concatenate([[0],np.cumsum(a[1:3000].astype(np.int64)**2)])
E=np.arange(M+1)-P[a[:M+1]]
F=lambda k:a[k].astype(np.int64)**2
n=np.arange(M);T=n-F(a[:M]);print("identity",np.all(E[n+1]==E[T]+1+F(a[n])-F(a[n+1])))
