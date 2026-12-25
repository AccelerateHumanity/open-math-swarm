# Independent recomputation for the PROOF review (exact rationals + floating complex).
from fractions import Fraction as F
import cmath, math
def kernel(p1,p2):   # defects n^-p1 in column 1, n^-p2 in column 2
    def G(n,k):
        if k==1: return F(1) if n==1 else F(0) if n==2 else 1-F(1,n**p1)
        if k==2 and n>=3: return 1-F(1,n**p2)
        return F(1)
    return G
def inverse(G,N):    # H[n][m] = partial sum A(n) for forcing delta_m, by forward substitution
    H=[[F(0)]*(N+1) for _ in range(N+1)]
    for m in range(1,N+1):
        a=[F(0)]*(N+1); A=F(0)
        for n in range(1,N+1):
            a[n]=(F(n==m)-sum(a[k]*G(n,k) for k in range(1,n) if a[k]))/G(n,n)
            A+=a[n]; H[n][m]=A
    return H
N=45
for p1,p2 in ((3,2),(5,2),(2,3)):
    H=inverse(kernel(p1,p2),N)
    for n in range(3,N+1):
        for m in range(1,n+1):
            assert H[n][m]==F(n==m)+(m==1)*F(1,n**p1)+(m==2)*F(1,n**p2)
    print("defects",(p1,p2),": H(n,1)=n^-%d, H(n,2)=n^-%d, H(n,m)=[n=m] for m>=3; checked 3<=n<=%d"%(p1,p2,N))
    # so A(n)=n^-b+n^-p1+2^-b n^-p2 ; coefficient of n^-min(p1,p2) is 1 or 2^-b, never 0
G=kernel(3,2); H=inverse(G,N)
assert H[1][1]==1 and H[2][1]==1 and H[2][2]==1 and all(G(n,n)==1 for n in range(1,N+1))
zeta32=2.6123753486854883
worst=0
for s in (0.1,0.3+2j,0.5,0.5-4j,1,1+1j,1.7,2,2.5+3j,4,6-2j):
    s=complex(s); th=max(0,s.real-.5); C=abs(s)*abs(s-1)
    S=0
    for k in range(1,20001):
        t=k**(s-1); S+=t
        if k>=2:
            E=s*t-(k**s-(k-1)**s if k>1 else 1)
            sup=max((k-1)**(s.real-2),k**(s.real-2))
            assert abs(E)<=C*sup*(1+1e-9)+1e-9*abs(k**s)*1e-3
        if k in (1,2,3,10,100,1000,20000):
            lhs=abs(s*S-k**s); rhs=abs(s-1)+C*k**th*2**1.5*zeta32
            assert lhs<=rhs*(1+1e-9)+1e-9; 
            if rhs: worst=max(worst,lhs/rhs)
    n=20000; z=-s
    T=s/n**s*S-(-z/n)*(n**-3.*(1/n)**(-z-1)+n**-2.*(2/n)**(-z-1))
    print("s=",s," transform at n=20000:",T)
print("sum bound holds at all tested points; max lhs/rhs =",worst)
# Appendix K side remark: kernel (n^2+k)/(n^2+n), homogeneous solution
M=3000; a=[0.0]*(M+1); A=B=0.0
for n in range(1,M+1):
    a[n]=1.0 if n==1 else -(n*n*A+B)/(n*n+n)
    A+=a[n]; B+=n*a[n]
    if n in(2,300,3000): print("App. K kernel: n",n,"A0",A,"n^2 A0",n*n*A)
