# I(Gamma(Z_n),x) by classes V_d, exact via Kronecker substitution; test unimodality / log-concavity
import sys
from math import gcd
from functools import lru_cache
def phi(n):
    r=n;p=2;m=n
    while p*p<=m:
        if m%p==0:
            while m%p==0:m//=p
            r-=r//p
        p+=1
    if m>1:r-=r//m
    return r
def coeffs(n):
    D=[d for d in range(2,n) if n%d==0]
    if not D: return [1]
    K=n+8; X=1<<K
    sz=[phi(n//d) for d in D]; cl=[d*d%n==0 for d in D]
    adj=[sum(1<<j for j,e in enumerate(D) if j!=i and d*e%n==0) for i,d in enumerate(D)]
    pw={}
    def P(m):
        if m not in pw: pw[m]=(1+X)**m
        return pw[m]
    @lru_cache(None)
    def I(mask):
        # isolated classes factor out
        f=1;best=-1;bd=0;tot=0;core=mask
        for i in range(len(D)):
            if mask>>i&1:
                k=bin(adj[i]&mask).count('1')
                if k==0:
                    core&=~(1<<i)
                    if cl[i]: f*=1+sz[i]*X
                    else: tot+=sz[i]
                elif k>bd: bd=k;best=i
        f*=P(tot)
        if core==0: return f
        if core!=mask: return f*I(core)
        i=best
        a=sz[i]*X if cl[i] else P(sz[i])-1
        r=core&~(1<<i)
        return I(r)+a*I(r&~adj[i])
    v=I((1<<len(D))-1); m=X-1; out=[]
    b=v.to_bytes((v.bit_length()+7)//8+1,'little')
    # unpack
    s=bin(v)[2:]; s=s.zfill(-(-len(s)//K)*K)
    return [int(s[j:j+K],2) for j in range(len(s)-K,-1,-K)]
def uni(c):
    i=0
    while i+1<len(c) and c[i]<=c[i+1]: i+=1
    while i+1<len(c) and c[i]>=c[i+1]: i+=1
    return i+1==len(c)
def lc(c): return all(c[i]**2>=c[i-1]*c[i+1] for i in range(1,len(c)-1))
if __name__=="__main__":
    assert coeffs(12)[1]==12-1-4
    bad=[];nlc=[]
    for n in range(2,int(sys.argv[1])):
        c=coeffs(n)
        if not uni(c): bad.append(n);print("NOT UNIMODAL",n,flush=True)
        elif not lc(c): nlc.append(n)
        if n%50==0: print(n,len(bad),len(nlc),nlc[:20],flush=True)
    print(bad,nlc)
