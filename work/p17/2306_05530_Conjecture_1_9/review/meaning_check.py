"""Literal check of the definitions of arXiv:2306.05530 (pp. 3, 5, 6), on matrices.
Monoids are given by their hole sets inside a small box; matrices are truncated to entries <= L+2,
beyond which every matrix of P(n,N) lies in S and in every U(n,N)_k that is tested."""
from itertools import product, chain, combinations
from fractions import Fraction as F
def mat(a):
    n=len(a)+1
    return tuple([(1,)+tuple(a)]+[tuple(int(i==j) for j in range(n)) for i in range(1,n)])
def inv(H,d,L):
    M={mat(a):a for a in product(range(L+3),repeat=d)}
    one=mat((0,)*d); S={x for x,a in M.items() if a not in H}
    Uk=lambda k:{x for x in M if max(map(max,x))>=k}|{one}
    r=next(k for k in range(1,L+3) if Uk(k)<=S)
    nM=len({one}|(S-Uk(r))); nM_alt=len(({one}|S)-Uk(r))
    D=[a for a in M.values() if any(all(p<=q for p,q in zip(a,h)) for h in H)]
    return r,r**d,nM,nM_alt,len(D),sum(a not in H for a in D)
def monoid(H):
    for h in H:
        for b in product(*[range(x+1) for x in h]):
            c=tuple(x-y for x,y in zip(h,b))
            if b not in H and c not in H: return False
    return True
for d,L in ((1,11),(2,2),(3,1)):
    pts=[a for a in product(range(L+1),repeat=d) if any(a)]
    N=bad=eq=altbad=dimbad=0
    for H in chain.from_iterable(combinations(pts,k) for k in range(len(pts)+1)):
        H=frozenset(H)
        if not monoid(H): continue
        r,cM,nM,alt,c,n=inv(H,d,L)
        if not H: print("d",d,"S=M: r,cM,nM,alt,c,n =",r,cM,nM,alt,c,n); continue
        assert c>0 and n>0 and r>=2 and cM==nM+len(H)
        N+=1; bad+=F(cM,c)>F(nM,n); eq+=F(cM,c)==F(nM,n)
        altbad+=F(cM,c)>F(alt,n); dimbad+=F(d*cM,c)>F(nM,n)
    print("d",d,"proper monoids",N,"violations",bad,"equalities",eq,
          "| violations if n_M omitted 1_n:",altbad,"| if c_M were d*r^d:",dimbad)
H={(x,0) for x in(1,3)}|{(x,y) for x in range(6) for y in(1,2,3)}|{(x,y) for x in(1,3) for y in(4,5)}
assert monoid(H); print("Example 6.12 (Figure 4): holes",len(H),"r,cM,nM,alt,c,n =",inv(H,2,6))
