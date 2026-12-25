# exact checks of the published arguments for Conjecture 5.4 of arXiv:2605.12822
from itertools import combinations_with_replacement as cwr
def mul(p,s,n):            # p * [n]_{q^s}
    L=len(p)+s*(n-1); o=[0]*L
    for t in range(L):
        o[t]=(p[t] if t<len(p) else 0)+(o[t-s] if t>=s else 0)-(p[t-s*n] if 0<=t-s*n<len(p) else 0)
    return o
def uni(c):
    i=0
    while i+1<len(c) and c[i]<=c[i+1]: i+=1
    return all(c[j]>=c[j+1] for j in range(i,len(c)-1))
idn=0
for r in range(2,9):
    for A in range(r,31):
        for b in range(2,12):
            l=mul(mul([1],1,A),r,b); m=mul([1],1,A+r*(b-1))
            if A>r:
                x=[0]*r+mul(mul([1],1,A-r),r,b-1)
                assert len(m)==len(l)==len(x)+r      # same centre
                m=[u+(x[i] if i<len(x) else 0) for i,u in enumerate(m)]
            assert l==m; idn+=1
ns=nn=0
for r in range(2,8):
    for k in range(1,5):
        for a in cwr(range(1,[0,30,22,14,9][k]+1),k):
            if any(x%r==0 for x in a): continue
            Q=sum(x//r for x in a); p=[1]
            for x in a: p=mul(p,1,x)
            for b in range(1,Q+5):
                c=mul(p,r,b)
                if b<=Q+1: assert uni(c); ns+=1
                elif k<=3:
                    res=sorted([x%r for x in a]+[1]*(3-k)); N=r*Q+res[0]+res[2]-1
                    assert c[N-1]-c[N]==min(res[0],r-res[2])>0 and 2*N<=len(c)-1 and not uni(c); nn+=1
print("identity",idn,"sufficiency",ns,"necessity k<=3",nn,"all pass")
