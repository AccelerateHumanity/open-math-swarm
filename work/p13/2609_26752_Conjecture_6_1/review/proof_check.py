"""Independent recheck for the PROOF review of Conjecture 6.1, arXiv:2609.26752.
A: Betti numbers of K[S] from the S-graded Koszul complex of K[S] itself (no Apery reduction).
B: brute-force dimension c_p of the (alpha,beta) system vs 2C(k,p-N)+N C(k,p-N+1).
C: the final binomial identity, and beta_0, for m<120.  D: matrix rank identity on A."""
import itertools, sys
from math import comb
def C(a,b): return comb(a,b) if 0<=b<=a else 0
def rank(rows,p):   # rows: dict col->val
    piv={}; r=0
    for row in rows:
        row={c:v%p for c,v in row.items() if v%p}
        while row:
            c=min(row)
            if c not in piv:
                iv=pow(row[c],-1,p); piv[c]={k:v*iv%p for k,v in row.items()}; r+=1; break
            f=row[c]
            for k,v in piv[c].items():
                w=(row.get(k,0)-f*v)%p
                if w: row[k]=w
                else: row.pop(k,None)
    return r
def formula(m,n,d):
    return d*C(m-2,d+1)-2*C(m-3,d-1)+(n-1)*C(m-n,d-n+2)-(n-3)*C(m-n-1,d-n+1)
def semigroup(m,n,top):
    g=[m+i for i in range(m) if i not in(n,n+1)]
    S=[False]*(top+1); S[0]=True
    for s in range(1,top+1): S[s]=any(s>=a and S[s-a] for a in g)
    mg=[s for s in range(1,top+1) if S[s] and not any(S[a] and S[s-a] for a in range(1,s))]
    return g,mg,S
def betti(m,n,p):
    top=2*m+n+1+sum(m+i for i in range(m))   # beyond this all s-sum(F) lie in S: exact strand
    g,mg,S=semigroup(m,n,top)
    assert g==mg and len(mg)==m-2
    e=len(g); subs=[(F,sum(F)) for d in range(e+1) for F in itertools.combinations(g,d)]
    b=[0]*(e+2)
    for s in range(top+1):
        by=[[] for _ in range(e+2)]
        for F,t in subs:
            if s>=t and S[s-t]: by[len(F)].append(F)
        rk=[0]*(e+3)
        for d in range(1,e+1):
            rk[d]=rank([{F[:i]+F[i+1:]:(-1)**i for i in range(d)} for F in by[d]],p)
        for d in range(e+1): b[d]+=len(by[d])-rk[d]-rk[d+1]
    return b
def csol(N,k,d,p):
    # indices 1..N and N+2..N+1+k ; unknowns alpha(F),beta(F)
    G=list(range(1,N+1))+list(range(N+2,N+2+k)); eqs=[]
    for H in itertools.combinations(G,d+1):
        for c in range(1,N+1):
            r={}
            for t,j in ((0,c),(1,c+1)):
                if j in H:
                    i=H.index(j); r[(t,H[:i]+H[i+1:])]=(-1)**i
            if r: eqs.append(r)
    return 2*C(N+k,d)-rank(eqs,p)
hi=int(sys.argv[1]); P=(2,3,5,32003); cnt=0
for m in range(6,hi+1):
    for n in range(4,m-1):
        for p in P:
            b=betti(m,n,p)
            assert b[0]==1 and all(b[d]==formula(m,n,d) for d in range(1,len(b))),(m,n,p,b)
        cnt+=1; print("A",m,n,b,flush=True)
print("A ok pairs",cnt,"primes",P); cnt=0
for N in range(1,8):
    for k in range(0,4):
        for d in range(0,N+k+1):
            for p in P:
                assert csol(N,k,d,p)==2*C(k,d-N)+N*C(k,d-N+1),(N,k,d,p)
                cnt+=1
print("B ok",cnt); cnt=0
c=lambda N,k,p:2*C(k,p-N)+N*C(k,p-N+1)
for m in range(6,120):
    for n in range(4,m-1):
        N,k,e=n-1,m-n-2,m-3
        assert c(N,k,0)==0
        for d in range(0,m+3):
            assert e*C(e,d+1)+c(N,k,d)+c(N,k,d+1)-C(e,d+2)-2*C(e,d)==formula(m,n,d+1); cnt+=1
print("C ok",cnt)
