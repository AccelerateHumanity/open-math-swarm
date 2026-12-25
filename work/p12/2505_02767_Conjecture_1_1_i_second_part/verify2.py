from math import comb
from sympy import symbols, factor, expand, Poly
def P(n,m): return [comb(n+k,k)**m for k in range(n+1)]
def pack(a,B): return int.from_bytes(b''.join(x.to_bytes(B,'little') for x in a),'little')
def D(n,m):
    A,B_,C=P(n-1,m),P(n,m),P(n+1,m)
    B=(2*max(C).bit_length()+16)//8+2
    x=pack(A,B)*pack(C,B); y=pack(B_,B)**2; L=2*n+1
    f=lambda z:[int.from_bytes(z.to_bytes(B*L,'little')[i*B:(i+1)*B],'little') for i in range(L)]
    return [u-v for u,v in zip(f(x),f(y))]
assert D(23,4)[2]==-2999950 and D(23,4)[1]==6914
# n=23: the q^2 coefficient is negative for every m>=4 (here 4<=m<=400)
c=lambda m:276**m+325**m-2*300**m+575**m-576**m
assert all(c(m)==D(23,m)[2] for m in range(1,20)) and all(c(m)<0 for m in range(4,401))
print("c(3),c(4),c(5)=",c(3),c(4),c(5))
# induction facts used in the proof
Bm=lambda m:576**m-575**m
print("m=5: 251*B-50*300^5 =",251*Bm(5)-50*300**5)
N,t=symbols('N t')
p=expand((N*(N-1)/2)**4+((N+1)*(N+2)/2)**4-2*(N*(N+1)/2)**4+(N*N-1)**4-N**8)
print("m=4, N=n+1: 8*c2 =",expand(8*p)); print("shifted N=24+t:",expand(8*p.subs(N,24+t)))
for m in (2,3): print("m=",m,"no negative coefficient for 1<=n<=250:",all(min(D(n,m))>=0 for n in range(1,251)))
