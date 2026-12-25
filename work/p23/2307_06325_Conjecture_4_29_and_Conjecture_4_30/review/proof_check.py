"""Independent recheck: E_n(1,x) mod p by two routes, exact periods, and a hand-checkable table."""
from math import comb
def seq(p,x,N):
    a=[1,1]
    while len(a)<N+2: a.append((a[-1]-x*a[-2])%p)
    return a
def explicit(p,x,n): # E_n(1,x)=sum_i C(n-i,i)(-x)^i
    return sum(comb(n-i,i)*pow(-x,i,p) for i in range(n//2+1))%p
for p in (5,7):
    M=p*(p*p-1); N=3*M; S=[seq(p,x,N) for x in range(p)]
    assert all(S[x][n]==explicit(p,x,n) for x in range(p) for n in range(M+2))
    assert all(S[x][M:M+2]==[1,1] for x in range(p))
    good=[n for n in range(N) if len({S[x][n] for x in range(p)})==p]
    print("p",p,"M",M,"PP n <",N,":",good)
    q=pow(4,-1,p)
    for x in range(p):
        per=next(k for k in range(1,M+1) if S[x][k:k+2]==[1,1])
        print(" x",x,"(=1/4)" if x==q else "","period",per,"values",*S[x][:per])
    # stage 1: x other than 1/4, n mod p^2-1; stage 2: value at 1/4 forced
    L=p*p-1; O=[x for x in range(p) if x!=q]
    c=[r for r in range(L) if len({S[x][r] for x in O})==p-1]
    for r in c:
        miss=(set(range(p))-{S[x][r] for x in O}).pop()
        print("  n mod",L,"=",r,"values",[(x,S[x][r]) for x in O],"need E_n(1/4)=",miss,
              "; n mod",M,"->",[(n,S[q][n]) for n in range(r,M,L)],"good",[n for n in range(r,M,L) if S[q][n]==miss])
# Staged elimination used in the written proof: survivors after adding one x at a time.
for p,stages in ((5,[(4,[0,3]),(12,[0,3,1]),(24,[0,3,1,2]),(120,[0,3,1,2,4])]),
                 (7,[(6,[0,1,5]),(24,[0,1,5,4]),(48,[0,1,5,4,6]),(48,[0,1,5,4,6,3]),(336,[0,1,5,4,6,3,2])])):
    for m,xs in stages:
        S={x:seq(p,x,2*m) for x in xs}
        assert all(S[x][m:m+2]==[1,1] for x in xs)
        print("p",p,"x in",xs,"n mod",m,"in",[r for r in range(m) if len({S[x][r] for x in xs})==len(xs)])
