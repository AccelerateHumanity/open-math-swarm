# Exhaustive check over K=F2, L=F_{2^n}, n=2,3,4: printed hypothesis (proper M) vs corrected (M=L too),
# against the conclusion for all nonzero S<=A, T<=B.  Subspaces are bitmasks of their elements.
import sys
def run(n,poly):
    N=1<<n
    def mul(a,b):
        r=0
        while b:
            if b&1: r^=a
            a<<=1
            if a&N: a^=poly
            b>>=1
        return r
    mt=[[mul(a,b) for b in range(N)] for a in range(N)]
    def span(g):
        s={0}
        for x in g:
            if x not in s: s|={x^y for y in s}
        return frozenset(s)
    subs={frozenset([0])}; fr=subs
    while fr:
        fr={span(list(s)+[x]) for s in fr for x in range(N) if x not in s}-subs; subs=subs|fr
    subs=[s for s in subs if len(s)>1]
    d=lambda s:len(s).bit_length()-1
    fields=[s for s in subs if len(s)>2 and 1 in s and all(mt[a][b] in s for a in s for b in s)]
    tr={M:{frozenset(mt[a][m] for m in M) for a in range(1,N)} for M in fields}
    bad=[(S,T) for S in subs for T in subs if d(span({mt[s][t] for s in S for t in T}))<d(S)+d(T)-1]
    mx={(M,A):max(d(X&A) for X in tr[M]) for M in fields for A in subs}
    c=dict(pairs=0,printed_hyp=0,printed_counterex=0,corrected_hyp=0,corrected_counterex=0,converse_fail=0)
    for A in subs:
        for B in subs:
            c['pairs']+=1
            ok=lambda F:all(mx[M,A]+mx[M,B]<=d(M)+1 for M in F)
            p=ok([M for M in fields if len(M)<N]); q=ok(fields)
            concl=not any(S<=A and T<=B for S,T in bad)
            c['printed_hyp']+=p; c['printed_counterex']+=p and not concl
            c['corrected_hyp']+=q; c['corrected_counterex']+=q and not concl
            c['converse_fail']+=concl and not q
    print('n =',n,c,flush=True)
run(2,7); run(3,11); run(4,19)
