# Bose-based (q-1) x q sonar sequence (Ruiz-Trujillo-Caicedo Thm 10 with Bose set), q = p^k.
import sys, itertools, random
from sympy import factorint
def polymulmod(a,b,mod,p):
    n=len(mod)-1; r=[0]*(2*n-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b): r[i+j]=(r[i+j]+x*y)%p
    for d in range(2*n-2,n-1,-1):
        c=r[d]
        if c:
            for t in range(n+1): r[d-n+t]=(r[d-n+t]-c*mod[t])%p
    return tuple(r[:n])
def find_prim_poly(p,n):
    N=p**n-1; fac=list(factorint(N))
    for coeffs in itertools.product(range(p),repeat=n):
        if coeffs[0]==0: continue
        mod=list(coeffs)+[1]  # monic
        x=tuple([0,1]+[0]*(n-2)) if n>1 else None
        # order of x must be N
        def pw(e):
            r=tuple([1]+[0]*(n-1)); b=x
            while e:
                if e&1: r=polymulmod(r,b,mod,p)
                b=polymulmod(b,b,mod,p); e>>=1
            return r
        one=tuple([1]+[0]*(n-1))
        if pw(N)!=one: continue
        if all(pw(N//f)!=one for f in fac): return mod
def bose(p,k):
    q=p**k; n=2*k; mod=find_prim_poly(p,n); N=q*q-1
    one=tuple([1]+[0]*(n-1)); th=tuple([0,1]+[0]*(n-2))
    log={}; cur=one
    for e in range(N): log[cur]=e; cur=polymulmod(cur,th,mod,p)
    assert len(log)==N
    # F_q = {0} U {theta^(j(q+1))}
    Fq=[tuple([0]*n)]
    inv={v:k for k,v in log.items()}
    for j in range(q-1): Fq.append(inv[j*(q+1)])
    alpha=th
    B=[log[tuple((alpha[t]+a[t])%p for t in range(n))] for a in Fq]
    res={}
    for a in B: res[a%(q+1)]=a
    assert sorted(res)==list(range(1,q+1)), "B3 fails"
    f=[res[i]//(q+1) for i in range(1,q+1)]
    return q,f
if __name__=="__main__":
    p,k=int(sys.argv[1]),int(sys.argv[2])
    q,f=bose(p,k)
    print(f"{q} bose q={q}:"," ".join(map(str,f)))
    print(f"{q-1} bose q={q}:"," ".join(map(str,f[:q-1])))
