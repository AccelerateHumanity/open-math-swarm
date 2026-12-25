# The simplex is not the worst body for circumscribed parallelotopes in dimension n >= 3

**Source.** *Banach-Mazur distance and related methods of comparing convex bodies*, arXiv:2611.21947, Section 9.1, Problems 35 and 37.

**Statements.** `C^n` is the class of convex bodies in `R^n` (compact, convex, nonempty interior), `P` a parallelotope, `T` an n-simplex, and
`vr(K,L) = inf (vol K / vol a(L))^(1/n)` over affine transformations `a` with `a(L) ⊂ K` (Definition 11).

* Problem 37: Is `vr(P,T) = max_{C in C^n} vr(P,C)`?
* Problem 35: What is the optimal constant in (66) (every `C in C^3` lies in a parallelepiped `P'` with `vol P' <= 3√2 vol C`; Makeev)? Is it equal to 3? Equivalently, is `max_{C in C^3} vr(P,C) = 3^{1/3}`?

**Verdict.** Problem 37: **no for every n >= 3**. (For n = 2 the answer is yes; this is classical and stated in the paper. For n = 1 it is trivial.) Problem 35: the constant is **not 3**; it is at least `24/7 = 3.428...`. Its exact value remains open; it lies in `[24/7, 3√2]`.

The counterexample is a simplex with one corner cut off. For n = 3 it is a tetrahedron with a corner cut off through the midpoints of three edges: the cut removes 1/8 of the volume, but the least circumscribed parallelepiped does not get smaller, so the ratio rises from 3 to 3·8/7 = 24/7.

Both answers are checked in Lean 4 (last section).

## Notation

`f_n` = the maximum of |det| over n×n matrices with entries 0, 1 (1, 1, 2, 3, 5, 9, ... for n = 1, 2, 3, ...).
`h_n` = the same maximum over 0/1 matrices that have a row (1,...,1).

Let `T = conv(0, e_1, ..., e_n) = {x >= 0, Σx <= 1}`, `vol T = 1/n!`. For `0 <= λ < 1` let
`C_λ = {x >= 0, λ <= Σx <= 1}`, `vol C_λ = (1-λ^n)/n!`. It contains `e_j` and `λe_j` for all j.

`vr(P,C)^n` is the least volume of a parallelotope containing C divided by vol C. If `a(C) ⊂ [0,1]^n` with a affine with linear part M, that parallelotope `a^{-1}([0,1]^n)` has volume `1/|det M|`, and every row of M is a linear functional of width <= 1 on C. Hence, for every C,

  `vr(P,C)^{-n} = vol(C) · max{|det M| : all rows of M have width <= 1 on C}`.  (1)

## Theorem

**(a)** If `0 <= λ < 1` and `h_n <= (1-λ) f_n`, then every M whose rows have width <= 1 on `C_λ` satisfies `|det M| <= f_n`. Hence `vr(P,C_λ)^n = n!/(f_n (1-λ^n))`, whereas `vr(P,T)^n = n!/f_n`.
**(b)** For `n >= 3`, `h_n < f_n`. So `λ = 1 - h_n/f_n > 0` is allowed in (a) (h_n >= 1, so λ < 1), and `vr(P,C_λ) > vr(P,T)`.

For n = 3: `f_3 = 2`, `h_3 = 1`, `λ = 1/2`, ratio `6/(2·7/8) = 24/7`.

### Proof of (a)

*Step 1: one row.* Let `u in R^n` have width <= 1 on `C_λ`. Comparing the values at `e_j`, `λe_j`:
`u_j - u_k <= 1`, `u_j - λu_k <= 1`, `λu_j - u_k <= 1` for all j, k. Let `g in R^n` satisfy, for some `F >= 0`,
`|Σ_{j in S} g_j| <= F` for all subsets S, and `|Σ_j g_j| <= (1-λ)F`.
Claim: `|<u,g>| <= F`.

First, if `0 <= y_j <= t` for all j, then `|<y,g>| <= tF`: indeed `<y,g> <= t·Σ_{g_j>0} g_j <= tF`, and the same for -g.
Let `a = max u_j`, `c = min u_j`.

* `c >= 0`: `<u,g> = cΣg_j + <u-c·1, g>`, so `|<u,g>| <= c(1-λ)F + (a-c)F = (a-λc)F <= F`.
* `a <= 0`: replace u by -u.
* `c < 0 < a`: split u into positive and negative parts: `|<u,g>| <= aF + (-c)F = (a-c)F <= F`.

*Step 2: all rows.* Expand the determinant along row k: `det M = Σ_j M_kj g_j`, where `g_j` is the (k,j) cofactor. Then `Σ_{j in S} g_j` is the determinant of M with row k replaced by the 0/1 vector `1_S`.

(B) Let row i of M be (1,...,1) and let every other row be either 0/1 or of width <= 1 on `C_λ`. Then `|det M| <= h_n`. Induction on the number of rows of the second kind. If there are none, this is the definition of `h_n`. Otherwise let k be such a row. Replacing it by `1_S` gives |det| <= h_n by induction; replacing it by (1,...,1) gives 0, since two rows are equal. Apply Step 1 with F = h_n.

(A) Let every row be 0/1 or of width <= 1. Then `|det M| <= f_n`. Induction in the same way: replacing row k by `1_S` gives <= f_n by induction, and replacing it by (1,...,1) gives <= h_n <= (1-λ)f_n by (B). Apply Step 1 with F = f_n.

By (1), `vr(P,C_λ)^{-n} <= f_n vol C_λ`. Equality holds: a 0/1 matrix has rows of width <= 1 on T, which contains `C_λ`. The case λ = 0 (allowed, as h_n <= f_n) gives `vr(P,T)^n = n!/f_n`. ∎

### Proof of (b)

Suppose `n >= 3` and `h_n = f_n =: F`.

*Claim 1. If A is a 0/1 matrix with row i equal to (1,...,1) and |det A| = F, then some column of A vanishes outside row i.* Let `g_j` be the cofactors of row i, multiplied by the sign of det A. Then `Σ_j g_j = F`. Replacing row i by the indicator of `{g_j > 0}` gives a 0/1 matrix, so `Σ_{g_j>0} g_j <= F`. Hence no `g_j` is negative. For `k ≠ i` we have `Σ_j A_kj g_j = 0`, so `A_kj g_j = 0` for all j. Some `g_j` is positive, and column j has the claimed property.

*Claim 2. For such an A and every k ≠ i there is a column of A equal to e_i + e_k.* Replace row k by (1,...,1) minus row k. The result is a 0/1 matrix, row i is unchanged, and the determinant only changes sign (the matrix with rows i and k both equal to (1,...,1) has determinant 0). Apply Claim 1 to it.

By the claims, some choice of n columns of A forms the matrix that is the identity except that row i is (1,...,1); its determinant is 1. So `A·Q` has determinant 1 for some integer matrix Q, and `|det A| = 1`. Hence F = 1. But then the matrix U with `U_ij = 1` for `i <= j` and 0 otherwise is 0/1, has first row (1,...,1) and |det U| = 1 = F, so by Claim 2 with k = 3 it has a column `e_1 + e_3`. It has none, since column j of U is `e_1 + ... + e_j`. Contradiction. ∎

*Remark.* In fact `h_n = f_{n-1}`, by the usual correspondence with ±1 matrices, as in the proof of Theorem 43 of the source. So the ratio obtained is
`(n!/f_n) / (1 - (1 - f_{n-1}/f_n)^n)`: 24/7 instead of 3 for n = 3, and 8.1 instead of 8 for n = 4. This remark is not used above.

## Problem 35

For n = 3, `C = C_{1/2}` has volume 7/48 and every parallelepiped containing it has volume at least 1/2. So the constant in (66) is at least 24/7. Theorem 43 of the source (for tetrahedra) is unaffected.

The example first found by computer, `conv{(0,0,0),(2,0,0),(0,2,0),(0,0,2),(1,-1,0),(0,-1,1)}`, is the same body up to an affine map: it is `{x, z >= 0, 0 <= x+y+z <= 2, x+z <= 1 + (x+y+z)/2}`, a tetrahedron with a corner cut off at half height.

In an earlier exploratory search of this project, 264 random local climbs all stopped at or below 24/7 (not repeated here). That is numerical evidence only; we do not claim that 24/7 is optimal. For n = 4 the value 8.1 is not optimal: cutting two corners with λ = 1/3 gives 648/79 = 8.2025 (exact computation, see below).

## Verification code

`verify.py` recomputes the minimum in exact rational arithmetic from the vertices of `{u : width <= 1}`, without using Step 1. (`vertices.py` and `geom.py` do the same for the body first found by computer and list its facets.) Run `python3 verify.py 4`. Results:

```
n 3 no cut:                max det 2,     min vol P / vol C = 3
n 3 one corner, 1/2:       max det 2,     24/7
n 3 one corner, 13/25:     max det 25/12, 1250/373 = 3.351
n 3 one corner, 12/25:     max det 2,     46875/13897 = 3.373
n 3 two corners, 1/4, 1/4: max det 2,     96/31 = 3.097
n 4 no cut:                max det 3,     8
n 4 one corner, 1/3:       max det 3,     81/10
n 4 two corners, 1/3, 1/3: max det 3,     648/79 = 8.2025
```

```python
# Exact check of the counterexamples: simplex conv(0,e_1..e_n) with corners cut.
# min vol of a circumscribed parallelotope = 1/max|det| over vertices of {u : width_C(u) <= 1}.
# These vertices are computed from scratch (no use of the lemma in the write-up).
from fractions import Fraction as F
import itertools, sys
from math import factorial
def det(M):
    M=[list(r) for r in M]; n=len(M); d=F(1)
    for c in range(n):
        p=next((r for r in range(c,n) if M[r][c]!=0),None)
        if p is None: return F(0)
        if p!=c: M[c],M[p]=M[p],M[c]; d=-d
        d*=M[c][c]
        for r in range(c+1,n):
            f=M[r][c]/M[c][c]
            if f: M[r]=[a-f*b for a,b in zip(M[r],M[c])]
    return d
def solve(R):  # R u = (1,..,1)
    n=len(R); M=[list(r)+[F(1)] for r in R]
    for c in range(n):
        p=next((r for r in range(c,n) if M[r][c]!=0),None)
        if p is None: return None
        M[c],M[p]=M[p],M[c]; x=M[c][c]; M[c]=[a/x for a in M[c]]
        for r in range(n):
            if r!=c and M[r][c]!=0:
                f=M[r][c]; M[r]=[a-f*b for a,b in zip(M[r],M[c])]
    return tuple(M[r][n] for r in range(n))
def body(n,cuts):
    """cuts: dict vertex -> l ; vertex v is replaced by the points l*w+(1-l)*v, w other vertices"""
    V=[tuple(F(int(i==j)) for i in range(n)) for j in range(-1,n)]
    P=[]
    for k,v in enumerate(V):
        if k in cuts:
            l=cuts[k]; P+=[tuple(l*a+(1-l)*b for a,b in zip(w,v)) for w in V if w!=v]
        else: P.append(v)
    return P, F(1-sum(l**n for l in cuts.values()))/factorial(n)
def run(n,cuts):
    P,vol=body(n,cuts)
    D=sorted({tuple(a-b for a,b in zip(p,q)) for p in P for q in P if p!=q})
    # keep irredundant-looking directions only (longest in each direction)
    best={}
    for d in D:
        k=next(x for x in d if x!=0); key=tuple(x/abs(k) for x in d)
        if key not in best or abs(k)>best[key][0]: best[key]=(abs(k),d)
    D=[d for _,d in best.values()]
    U=set()
    for T in itertools.combinations(D,n):
        u=solve(T)
        if u and all(sum(a*b for a,b in zip(u,d))<=1 for d in D): U.add(max(u,tuple(-x for x in u)))
    m=max(abs(det(T)) for T in itertools.combinations(sorted(U),n))
    print("n",n,"cuts",{k:str(v) for k,v in cuts.items()},"vertices/2",len(U),"max det",m,"vol",vol,"min vol P/vol C =",1/(m*vol),float(1/(m*vol)),flush=True)
h=F(1,2); t=F(1,3)
run(3,{}); run(3,{0:h}); run(3,{0:h+F(1,50)}); run(3,{0:h-F(1,50)})
run(3,{0:F(1,4),1:F(1,4)})
if len(sys.argv)>1:
    run(4,{}); run(4,{0:t}); run(4,{0:t,1:t})
```

## Lean

Two files were accepted by the checker (axioms: propext, Classical.choice, Quot.sound only).

* `solution.lean` (Problem 37, disproof). `Statement` says: for every n >= 1, every parallelotope P and simplex T in R^n, `vr(P,T)` is the greatest element of `{vr(P,C) : C a convex body}`. It also contains `not_extremal_of_three_le`, the failure in *every* dimension n >= 3. That file uses λ = 1/f_n, which is enough for strict inequality.
* `problem35.lean` (Problem 35, disproof of "equal to 3"). `Statement` says: every convex body C in R^3 lies in a parallelepiped of volume <= 3 vol C. It also contains `exists_24_7`, the bound 24/7.

## What remains uncertain

* The optimal constant in Problem 35, and the maximum of `vr(P,C)` for n >= 3, remain open.
* Novelty. We found no earlier counterexample. The original papers of Makeev and Radziszewski were not opened (only an abstract and the source's account of them). GitHub searches were mostly refused because of rate limits, and Zenodo, Semantic Scholar and similar sites could not be reached.

## Correction (December 25, 2026): not first

Project Diderot, 'Discrete mathematics and number theory: Batch 29', result 1, 'The simplex is not extremal for enclosing parallelotopes', 27 November 2026, https://projectdiderot.com/papers/312d9fd0-d54c-4df1-8808-d8f89816b46d , already refutes both problems (Problem 35 in dimension 3, Problem 37 in every dimension n of at least 3 where n+1 admits a Hadamard matrix). Our example covers every dimension from 3 on and gives a larger ratio in dimension 3 (24/7).

Our work was found independently and is checked in Lean, but it is not the first.

## References

1. Banach-Mazur distance and related methods of comparing convex bodies, arXiv:2611.21947 (Problems 35, 37; Theorems 39, 43).
2. V. V. Makeev, On the volume of parallelepipeds circumscribed about a three-dimensional convex body, Zap. Nauchn. Sem. POMI 329 (2005), 79-87; J. Math. Sci. (N.Y.) 140 (2007), 542-547. (Not opened; cited from 1.)
