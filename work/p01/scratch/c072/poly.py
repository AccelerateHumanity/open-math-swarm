# BBFM Conjectures 1,3,4 (arXiv 2605.21718): num(n,x) irreducible over Q? even part unimodal? den log-concave?
import sys,time
from flint import fmpz_poly
def den(n):
    p=fmpz_poly([1])
    for i in range(1,n+1): p*=fmpz_poly([1]+[0]*(i-1)+[1])**(n//i)
    return p
def one(i): return fmpz_poly([1]+[0]*(i-1)+[1])
def num(n):
    # sum over partitions of prod (1+x^i)^(n//i-m_i): dp over i
    dp=[fmpz_poly([0]) for _ in range(n+1)]; dp[0]=fmpz_poly([1])
    for i in range(1,n+1):
        k=n//i; pw=[fmpz_poly([1])]
        for _ in range(k): pw.append(pw[-1]*one(i))
        nd=[fmpz_poly([0]) for _ in range(n+1)]
        for s in range(n+1):
            if dp[s]==0: continue
            for m in range(0,(n-s)//i+1): nd[s+m*i]+=dp[s]*pw[k-m]
        dp=nd
    return dp[n]
def uni(a):
    i=0
    while i+1<len(a) and a[i]<=a[i+1]: i+=1
    while i+1<len(a) and a[i]>=a[i+1]: i+=1
    return i+1==len(a)
for n in range(1,int(sys.argv[1])+1):
    t=time.time(); A=num(n); D=den(n); g=A.gcd(D); N=A//g
    c=[int(x) for x in N.coeffs()]; dc=[int(x) for x in D.coeffs()]
    lc=all(dc[i]**2>=dc[i-1]*dc[i+1] for i in range(1,len(dc)-1))
    fac='-'
    if n<=int(sys.argv[2]):
        ct,f=N.factor(); fac=(int(ct),[(p.degree(),e) for p,e in f])
    print(n,'deg',N.degree(),'fac',fac,'even unimodal',uni(c[0::2]),'odd',uni(c[1::2]),'full',uni(c),'den* logconc',lc,round(time.time()-t,1),flush=True)
