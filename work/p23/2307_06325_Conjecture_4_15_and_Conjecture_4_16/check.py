# Verify E'_n(1,1/4) mod p: explicit sum (paper Remark 4.1), closed form, minimal period.
from math import comb
from sympy import primerange, n_order
def seq_sum(p,N):
    x=pow(4,-1,p); out=[]
    for n in range(N+1):
        s=sum(comb(n-i,i)*i*(-1)**i*pow(x,i-1,p) for i in range(1,n//2+1))%p
        out.append(s)
    return out
def minper(a):  # a[1..], minimal T with a[n+T]=a[n] for all n>=1 within range
    L=len(a)-1
    for T in range(1,L//2+1):
        if all(a[n+T]==a[n] for n in range(1,L-T+1)): return T
for p in primerange(5,140):
    o=n_order(2,p); N=3*p*o+5
    a=seq_sum(p,N)
    inv3=pow(3,-1,p)
    cf=[(-2*inv3*(n**3-n)*pow(pow(2,n,p),-1,p))%p for n in range(N+1)]
    assert a==cf
    T=minper(a); merz=(p+1)&p==0
    conj=p*(p-1)//2 if merz else p*(p-1)
    print(p,"Mersenne" if merz else "", "minper",T,"p*ord",p*o,"conj",conj,"OK" if T==conj else "FAILS")
