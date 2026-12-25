# Valuation-0 check: S_p^(k) mod p, via S = sum conj(x)^k * N(x)^{-k}, all reduced mod p.
import sys
def Smodp(p,k):
    re=im=0
    for n in range(1,p):
        for m in range(1,p):
            N=(n*n+m*m)%p
            if N==0: continue
            w=pow(N,-k,p)
            # conj(x)^k = (n - m i)^k mod p
            a,b=1,0; ba,bb=n%p,(-m)%p; e=k
            while e:
                if e&1: a,b=(a*ba-b*bb)%p,(a*bb+b*ba)%p
                ba,bb=(ba*ba-bb*bb)%p,(2*ba*bb)%p; e>>=1
            re=(re+a*w)%p; im=(im+b*w)%p
    return re,im
for p in [19,23,29,31,37,41,43]:
    bad=[k for k in range(1,4*p*p) if Smodp(p,k)!=(0,0)]
    print(p, bad[:12], "k=p^2-1:", Smodp(p,p*p-1), "k=p-1:",Smodp(p,p-1))
