import sys
from flint import nmod_mat,nmod_poly
from sympy import isprime,nextprime
lo,hi,st=map(int,sys.argv[1:4])
P=[isprime(k) for k in range(2*hi+3)]
worst=0;done=0
for n in range(lo,hi,st):
    M=[[int(P[i+j]) for j in range(1,n+1)] for i in range(1,n+1)]
    p=10**6+3;poss=(1<<(n+1))-1;c1=c2=False;k=0
    while k<150:
        k+=1;f=nmod_mat(M,p).charpoly()
        c=[int(x) for x in f.coeffs()]
        if not c1:
            g=nmod_poly([(-x if i%2 else x)%p for i,x in enumerate(c)],p)
            if c[0]!=0 and f.gcd(g).degree()==0: c1=True
        if not c2:
            s=1
            fac=f.factor()[1]
            if all(e==1 for _,e in fac):
                for h,e in fac: s|=s<<h.degree()
                poss&=s
                if poss==(1|(1<<n)): c2=True
        if c1 and c2: break
        p=nextprime(p+1000*k)
    worst=max(worst,k)
    if not(c1 and c2): print("FAIL",n,"conj2 ok" if c1 else "conj2 fail","irr" if c2 else "not certified irr",[i for i in range(n+1) if poss>>i&1][:12],flush=True)
    done=n
print("done",lo,done,st,"worst primes",worst)
