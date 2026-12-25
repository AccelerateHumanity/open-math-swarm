# Check paper's Examples 48/50 with the Lean conventions (blocks = SET of supports).
import itertools
def run(p,e,modpoly):
    # elements of F_{p^e} as tuples; multiplication mod modpoly (monic, list of coeffs low->high, length e+1)
    els=list(itertools.product(range(p),repeat=e))
    def mul(a,b):
        r=[0]*(2*e-1)
        for i in range(e):
            for j in range(e): r[i+j]=(r[i+j]+a[i]*b[j])%p
        for k in range(2*e-2,e-1,-1):
            c=r[k]
            if c:
                for t in range(e+1): r[k-e+t]=(r[k-e+t]-c*modpoly[t])%p
        return tuple(r[:e])
    def frob(a): 
        r=a
        for _ in range(p-1): r=mul(r,a)
        return r
    def tr(a):
        s=[0]*e; x=a
        for _ in range(e):
            s=[(s[i]+x[i])%p for i in range(e)]; x=frob(x)
        assert all(v==0 for v in s[1:]); return s[0]
    n=len(els); f=[tr(mul(x,x)) for x in els]
    T={(b,x):tr(mul(b,x)) for b in els for x in els}
    words=set()
    for a in range(p):
        for b in els:
            for c in range(p):
                words.add(tuple((a*f[i]+T[(b,x)]+c)%p for i,x in enumerate(els)))
    nz=[w for w in words if any(w)]
    d=min(sum(1 for v in w if v) for w in nz)
    blocks={frozenset(i for i,v in enumerate(w) if v) for w in nz if sum(1 for v in w if v)==d}
    lam=[sum(1 for B in blocks if i in B) for i in range(n)]
    print("C_f",p,e,"d",d,"lambda set",set(lam))
    # dual weight-3 words: v perp C iff sum v_i * g_i =0 for generators g: 1, f, Tr(b_j x)
    gens=[[1]*n,f]+[[T[(b,x)] for x in els] for b in els if sum(b)==1 and max(b)==1]
    G=[[g[i] for g in gens] for i in range(n)]
    blocks=set()
    for S in itertools.combinations(range(n),3):
        for co in itertools.product(range(1,p),repeat=3):
            if all(sum(co[k]*G[S[k]][j] for k in range(3))%p==0 for j in range(len(gens))):
                blocks.add(frozenset(S))
    # check no weight<=2 dual words
    small=any(all(sum(co[k]*G[S[k]][j] for k in range(len(S)))%p==0 for j in range(len(gens))) for r in (1,2) for S in itertools.combinations(range(n),r) for co in itertools.product(range(1,p),repeat=r))
    lam=[sum(1 for B in blocks if i in B) for i in range(n)]
    print("dual: weight<3 exist?",small,"lambda set for weight 3",set(lam))
run(3,3,[1,2,0,1])  # x^3+2x+1 irreducible over F3
run(5,2,[2,1,1])    # x^2+x+2 over F5 (primitive) ; f=Tr(x^2) variant
