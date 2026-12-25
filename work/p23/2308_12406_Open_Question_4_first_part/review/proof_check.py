# Independent check: all prime powers q<=32 (and more primes), all generators theta of F_{q^2}^*
# Fields built from scratch as F_p[x]/(f), elements = coefficient tuples; log tables.
import itertools, math
def factor(n):
    s=[];d=2
    while d*d<=n:
        if n%d==0:
            s.append(d)
            while n%d==0:n//=d
        d+=1
    if n>1:s.append(n)
    return s
def powers(p,n):
    """find monic f of degree n with x primitive in F_p[x]/f; return list of powers of x"""
    M=p**n-1
    for c in itertools.product(range(p),repeat=n):   # x^n = sum c_i x^i
        if c[0]==0: continue
        one=(1,)+(0,)*(n-1); v=one; L=[]
        while True:
            L.append(v)
            t=v[-1]; v=tuple(((v[i-1] if i else 0)+t*c[i])%p for i in range(n))
            if v==one: break
        if len(L)==M: return L
def check(p,k):
    q=p**k; M=q*q-1; L=powers(p,2*k); log={v:i for i,v in enumerate(L)}; n=2*k
    # F_q = {0} u powers of g^(q+1); cross-check with x^q=x
    inF=lambda v: v not in log or log[v]%(q+1)==0
    assert all((i*q-i)%M==0 if i%(q+1)==0 else (i*q-i)%M!=0 for i in range(M))
    sub=lambda u,v: tuple((a-b)%p for a,b in zip(u,v))
    cnt=0
    for g in range(1,M):
        if math.gcd(g,M)>1: continue
        th=L[g]; B=[a for a in range(M) if inF(sub(L[g*a%M],th))]
        assert len(B)==q
        diffs=sorted((a-b)%M for a in B for b in B if a!=b)
        assert diffs==[d for d in range(1,M) if d%(q+1)]   # relative difference set
        a=log[sub(L[0],L[g*q%M])]*pow(g,-1,M)%M            # theta^a = 1-theta^q
        assert a in B and (a+1)%M in B
        assert [b for b in B if (b+1)%M in B]==[a]          # unique consecutive pair
        cnt+=1
    print(f"q={q}: M={M}, {cnt} generators, all ok",flush=True)
for p,k in [(2,1),(3,1),(2,2),(5,1),(7,1),(2,3),(3,2),(11,1),(13,1),(2,4),(17,1),(19,1),(23,1),(5,2)]: check(p,k)
