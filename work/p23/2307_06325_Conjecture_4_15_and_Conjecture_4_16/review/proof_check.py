# Independent recomputation. a_n = E_n'(1,1/4) mod p for n>=1, two ways:
#  (A) full polynomials in F_p[x] from the recurrence, formal derivative, Horner at 4^{-1} (small p)
#  (B) 4-term linear recurrence state (E_n,E_{n+1},E'_n,E'_{n+1}).
# The state returns to its start at T0, so a is purely periodic with period T0 and its
# least period is a divisor of T0: test all divisors over a full cycle.
def inv(a,p): return pow(a,p-2,p)
def polyseq(p,N):
    x=inv(4,p); a=[1]; b=[1]; out=[]
    for n in range(N+1):
        v=0
        for i in range(len(a)-1,0,-1): v=(v*x+i*a[i])%p
        out.append(v)
        c=[0]*max(len(b),len(a)+1)
        for i,t in enumerate(b): c[i]=t
        for i,t in enumerate(a): c[i+1]=(c[i+1]-t)%p
        while len(c)>1 and c[-1]==0: c.pop()
        a,b=b,c
    return out
def state(p):
    x=inv(4,p); s0=(1,1,0,0); s=s0; out=[]
    while True:
        out.append(s[2]); e,f,d,g=s
        s=(f,(f-x*e)%p,g,(g-e-x*d)%p)
        if s==s0: return out
def order2(p):
    k=1;t=2%p
    while t!=1: t=2*t%p;k+=1
    return k
def least(a):
    T0=len(a); aa=a+a
    for T in range(1,T0+1):
        if T0%T==0 and aa[T:T+T0]==a: return T
primes=[p for p in range(5,400) if all(p%q for q in range(2,int(p**.5)+1))]
for p in primes:
    a=state(p); T0=len(a); L=least(a); o=order2(p); c=-2*inv(3,p)%p; h=inv(2,p)
    assert all(a[n]==c*(n**3-n)*pow(h,n,p)%p for n in range(T0))
    assert L==T0==p*o,(p,L,T0,o)
    mers=(p&(p+1))==0
    conj=p*(p-1)//(2 if mers else 1)
    if p<=43 or mers: print(p,'Mersenne' if mers else '','state period',T0,'least',L,'conjectured',conj,'OK' if conj==L else 'FAILS')
fails=[p for p in primes if (p&(p+1))!=0 and order2(p)!=p-1]
print('4.15 fails for',len(fails),'of',sum((p&(p+1))!=0 for p in primes),'nonMersenne primes 5..399:',fails[:12])
for p,T in((5,20),(7,21),(17,136),(31,155)):
    v=polyseq(p,3*T); a=state(p)
    assert all(v[n]==a[n%len(a)] for n in range(3*T+1))
    # brute force every T' (not only divisors), n>=1
    m=next(t for t in range(1,T+1) if all(v[n+t]==v[n] for n in range(1,2*T+1)))
    print('polynomial route p=',p,'least period (all candidates)',m); assert m==T
