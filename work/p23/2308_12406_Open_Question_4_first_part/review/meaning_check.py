"""Independent check: for every prime power q<=13 and EVERY generator theta of F_{q^2}^*,
B={a: theta^a-theta in F_q}. F_q tested as image of prime-subfield closure {x: x^q=x}, and size checked.
Checks |B|=q, a consecutive pair exists, differences = nonmultiples of q+1 once each,
and that the affine formulation ({1,2} in d*B+s, gcd(d,M)=1) agrees."""
from math import gcd
from itertools import product
def factor(q):
    for p in range(2,q+1):
        if q%p==0:
            k=0
            while q%p==0: q//=p;k+=1
            return (p,k) if q==1 else None
def field(p,n):
    # find primitive monic poly degree n: x has order p^n-1
    N=p**n-1
    for c in product(range(p),repeat=n):
        if c[0]==0: continue
        e=[1]+[0]*(n-1); pw=[]; seen=set()
        for i in range(N):
            t=tuple(e)
            if t in seen: break
            seen.add(t); pw.append(t)
            top=e[-1]; e=[0]+e[:-1]
            e=[(a-top*b)%p for a,b in zip(e,c)]
        if len(pw)==N: return pw
for q in range(2,14):
    f=factor(q)
    if not f: continue
    p,k=f; M=q*q-1; pw=field(p,2*k)
    lg={v:i for i,v in enumerate(pw)}
    zero=(0,)*(2*k)
    Fq={zero}|{v for v in pw if lg[v]*(q-1)%M==0}
    assert len(Fq)==q
    assert all(tuple((a+b)%p for a,b in zip(u,v)) in Fq for u in Fq for v in Fq)  # additive, so a subfield
    gens=[t for t in range(1,M+1) if gcd(t,M)==1]
    for t in gens:
        th=pw[t%M]
        B=[a for a in range(M) if tuple((x-y)%p for x,y in zip(pw[a*t%M],th)) in Fq]
        S=set(B)
        assert len(B)==q
        assert sum((a+1)%M in S for a in B)==1
        D=sorted((a-b)%M for a in B for b in B if a!=b)
        assert D==[d for d in range(1,M) if d%(q+1)]
        assert any(gcd(d,M)==1 for d in D)
        if q<=5:
            assert any({1%M,2%M}<={(d*a+s)%M for a in B} for d in gens for s in range(M))
    print(q,"M",M,"generators",len(gens),"ok; B for theta=x:",[a for a in range(M) if tuple((x-y)%p for x,y in zip(pw[a],pw[1%M])) in Fq] )
