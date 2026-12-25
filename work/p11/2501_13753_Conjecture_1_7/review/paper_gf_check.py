# Evaluates the paper's own generating function (3.1) (Theorem 3.1, quoted there from Craig-Dawsey-Han).
from functools import lru_cache
N=100
def mul(a,b):
    c=[0]*(N+1)
    for i,x in enumerate(a):
        if x:
            for j in range(N+1-i): c[i+j]+=x*b[j]
    return c
def sh(a,s): return ([0]*s+a)[:N+1]
@lru_cache(None)
def gb(n,k):   # Gaussian binomial in q^2
    if k<0 or k>n: return (0,)*(N+1)
    if k==0: return (1,)+(0,)*N
    return tuple(x+y for x,y in zip(gb(n-1,k-1),sh(list(gb(n-1,k)),2*k)))
def geo(s,e): return [1 if m>=e and (m-e)%s==0 else 0 for m in range(N+1)]
P=[1]+[0]*N
for i in range(1,N+1):
    for m in range(N,i-1,-1): P[m]+=P[m-i]
def b(i):
    T=[0]*(N+1)
    for top,J,off,ex,d in ((lambda j:i-j-1,(i+1)//2,lambda j:i,lambda k:k*k,0),(lambda j:i-j-2,i//2,lambda j:3*i-4*j-3,lambda k:k*k+2*k,2)):
        for j in range(J):
            S=[0]*(N+1)
            for k in range(j+1):
                t=mul(gb(j,k),geo(2*i+2*k-4*j-d,off(j)+ex(k)))
                S=[x+(-1)**k*y for x,y in zip(S,t)]
            T=[x+y for x,y in zip(T,mul(gb(top(j),j),S))]
    return mul(P,T)
B={i:b(i) for i in range(1,22)}
print("b3(82),b4(82)",B[3][82],B[4][82]," b10(13),b11(13)",B[10][13],B[11][13])
for k in range(4,21,2): print(k,[n for n in range(N+1) if B[k][n]<B[k+1][n]])
