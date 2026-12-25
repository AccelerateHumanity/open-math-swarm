"""Independent check over F_{2^n}/F_2 (n=2,3,4). A subspace is a frozenset of ints.
(1) A=B=S=T=L with n prime violates the printed conjecture.
(2) For all pairs (A,B) of nonzero subspaces: count failures of the printed conjecture
    (hypothesis over K<M<L) and of the corrected one (hypothesis over K<M<=L).
The conclusion is tested for all nonzero S<=A, T<=B."""
from itertools import product
from math import log2
POLY={2:0b111,3:0b1011,4:0b10011}
def run(n):
    q=1<<n
    def mul(a,b):
        r=0
        while b:
            if b&1:r^=a
            a<<=1
            if a&q:a^=POLY[n]
            b>>=1
        return r
    mt=[[mul(a,b) for b in range(q)] for a in range(q)]
    def span(g):
        s={0}
        for x in g:
            if x not in s: s|={x^y for y in s}
        return frozenset(s)
    dim=lambda s:len(s).bit_length()-1
    subs={span([])}
    todo=list(subs)
    while todo:
        s=todo.pop()
        for x in range(q):
            t=span(list(s)+[x])
            if t not in subs: subs.add(t);todo.append(t)
    subs=[s for s in subs if len(s)>1]
    fields=[s for s in subs if 1 in s and len(s)>2 and all(mt[a][b] in s for a in s for b in s)]
    prod={(S,T):dim(span({mt[a][b] for a in S for b in T})) for S in subs for T in subs}
    bad={(S,T) for S,T in prod if prod[S,T]<dim(S)+dim(T)-1}
    mx={(M,A):max(dim(frozenset(mt[a][m] for m in M)&A) for a in range(q)) for M in fields for A in subs}
    below={A:[S for S in subs if S<=A] for A in subs}
    L=frozenset(range(q)); printed=corr=okc=0
    for A,B in product(subs,subs):
        hyp=lambda Ms:all(mx[M,A]+mx[M,B]<=dim(M)+1 for M in Ms)
        fail=any((S,T) in bad for S in below[A] for T in below[B])
        h1=hyp([M for M in fields if M!=L]); h2=hyp(fields)
        printed+=h1 and fail; corr+=h2 and fail; okc+=h2
    print(f"n={n} subspaces={len(subs)} field dims={sorted(map(dim,fields))} dim(LL)={prod[L,L]} need={2*n-1} "
          f"printed failures={printed} corrected: pairs with hypothesis={okc}, failures={corr}")
for n in (2,3,4): run(n)
