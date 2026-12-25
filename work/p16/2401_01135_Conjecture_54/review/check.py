# Independent check: for f = Tr(w x^2) over GF(p^e), count codewords of C_f (and C_f^perp
# when small) by (value at x0 = 1, weight) for every x0; verify independence of x0 and
# the 1-design property of min-weight supports.
import itertools, sys
from collections import Counter
def field(p,e,mod):  # mod: monic irreducible coeffs low->high, length e+1
    els=list(itertools.product(range(p),repeat=e))
    def mul(a,b):
        r=[0]*(2*e-1)
        for i in range(e):
            for j in range(e): r[i+j]=(r[i+j]+a[i]*b[j])%p
        for k in range(2*e-2,e-1,-1):
            c=r[k]
            if c:
                for i in range(e+1): r[k-e+i]=(r[k-e+i]-c*mod[i])%p
        return tuple(r[:e])
    def add(a,b): return tuple((x+y)%p for x,y in zip(a,b))
    def tr(a):
        s=(0,)*e; y=a
        for _ in range(e): s=add(s,y); y=pw(y,p)
        assert all(v==0 for v in s[1:]); return s[0]
    def pw(a,n):
        r=tuple([1]+[0]*(e-1))
        for _ in range(n): r=mul(r,a)
        return r
    return els,mul,add,tr
def run(p,e,mod,w,dual):
    els,mul,add,tr=field(p,e,mod); q=len(els)
    f=[tr(mul(w,mul(x,x))) for x in els]
    T=[[tr(mul(b,x)) for x in els] for b in els]
    code=set()
    for a in range(p):
        for bi in range(q):
            for c in range(p):
                code.add(tuple((a*f[i]+T[bi][i]+c)%p for i in range(q)))
    assert len(code)==p**(e+2)
    def stats(C):
        res=[]
        for x0 in range(q):
            res.append(Counter((v[x0],sum(1 for t in v if t)) for v in C))
        return res
    s=stats(code); print(p,e,w,"C_f regular:",all(r==s[0] for r in s))
    d=min(sum(1 for t in v if t) for v in code if any(v))
    blocks={frozenset(i for i in range(q) if v[i]) for v in code if sum(1 for t in v if t)==d}
    print(" C_f d=",d,"lambda per point:",set(sum(1 for B in blocks if i in B) for i in range(q)))
    # dual min weight words: enumerate weight 3 and 4 words orthogonal to generators
    gens=[f]+[T[bi] for bi in range(q)]+[[1]*q]
    G=[g for g in gens]
    for wt in (1,2,3,4):
        blocksd=set(); 
        for S in itertools.combinations(range(q),wt):
            for vals in itertools.product(range(1,p),repeat=wt):
                if vals[0]!=1: continue
                if all(sum(vals[k]*g[S[k]] for k in range(wt))%p==0 for g in G):
                    blocksd.add(S)
        if blocksd:
            print(" dual d=",wt,"lambda per point:",set(sum(1 for B in blocksd if i in B) for i in range(q)))
            break
# GF(9): x^2+1 irreducible mod 3 ; GF(27): x^3+2x+1 ; GF(25): x^2+x+2 ? check
one=lambda e:tuple([1]+[0]*(e-1))
run(3,2,[1,0,1],one(2),True)
run(3,2,[1,0,1],(1,1),True)   # nonsquare multiple -> other sign (possibly excluded case)
run(3,3,[1,2,0,1],one(3),True)
run(5,2,[2,1,1],one(2),True)
run(5,2,[2,1,1],(0,1),True)
