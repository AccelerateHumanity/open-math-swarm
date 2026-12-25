# Conjecture 7.8 (b) of arXiv:2604.02964 is false

**Source.** A. Hardt, R. Hodges, H. Yin, *The record statistic and forward stability of Schubert products*, arXiv:2604.02964v2, Conjecture 7.8 (b), Definition 7.6, formula (1.2).

**Statement.** If u, v are independent and uniform on Lev_n (the maximal Levi-spherical permutations in S_n), then E[FS(u,v)] = (5/4) n + O(1).

**Verdict.** False. We prove E[FS(u,v)] >= 1.2501 (n-1) - 38 for all n >= 12, so E[FS(u,v)] - (5/4)n is unbounded. The proof is accepted by the Lean checker (`solution.lean`, id `own_arXiv_2604_02964_Conjecture_7_8_b_823592aa`, axioms propext, Classical.choice, Quot.sound only). The coefficient 5/4 is off by at least 0.0001; the argument gives 1.250193... as lower bound for the linear coefficient. As Conjecture 7.8 is the conjunction of (a) and (b), it is false as printed; part (a), on smooth permutations, is not affected.

## Definitions used

- Boolean: a product of simple transpositions with none repeated (Section 1.1 of the paper).
- I(w) = {i < n : w^-1(i) > w^-1(i+1)}, w_0(I) the longest element of W_I, and Lev_n = {w in S_n : w_0(I(w)) w is Boolean}. This is the combinatorial criterion displayed in Definition 7.6 (from Gao-Hodges-Yong), not the geometric definition.
- Lambda_i(w) = number of non-records at positions >= i, and FS(u,v) = max over 1 <= i <= 1+max(FS(u),FS(v)) of Lambda_i(u)+Lambda_i(v)+i-1. This is formula (1.2) of the paper, the Hardt-Wallach theorem. **We take this theorem as the definition of FS(u,v)**; the Lean file does not define it through Schubert polynomials.

## Proof

**Step 1 (records).** The term i=1 gives FS(u,v) >= Lambda_1(u)+Lambda_1(v) = 2n - rec(u) - rec(v), so E[FS(u,v)] >= 2n - 2E[rec(w)], w uniform on Lev_n. It suffices to bound the mean number of records.

**Step 2 (blocks).** Let w in Lev_n, I = I(w), and put c = (w_0(I) w)^-1, so w^-1 = c w_0(I). A subset I of {1,...,n-1} cuts [n] into intervals ("blocks"; i, i+1 are together iff i in I), and w_0(I) reverses every block. The condition I(w)=I says precisely:

- (E) c(i) < c(i+1) for i in I (c increases on each block);
- (C) c(first position of J) < c(last position of J') for consecutive blocks J, J'.

So w <-> (c,I) is a bijection from Lev_n to the pairs with c Boolean satisfying (E) and (C); the inverse of a Boolean permutation is Boolean. If j is a record of w, then w(j) is the last element of its block, and the first element u of that block satisfies c(u) < c(u') for all u' > u. The map j -> u is injective. Hence rec(w) <= r(c,I), the number of block-first u with c(u) < c(u') for all u'>u.

**Step 3 (growing Boolean permutations).** Every Boolean c' in S_(m+1) is c, c s_m ("R") or s_m c ("L") with c Boolean in S_m: in a repetition-free word the letter s_m occurs at most once, s_(m-1) lies on at most one side of it, and s_m commutes with everything on the other side. The representation is unique if L is used only when c(m) != m. With each extension the new position m+1 either joins the last block ("J") or starts a new one ("N").

**Step 4 (automaton).** Write z = c(m), a = first position of the last block, q = first position of the block before it, y = m-1. Keep the pairs in which (E) holds except possibly on the edge {m-1,m}, and (C) holds except possibly for the last block; exactly these conditions are inherited by truncation. Nine states:

| state | meaning |
|---|---|
| s0 | z=m, a=m |
| s1 | z=m, a<m |
| vm | a<m, z<c(y), z<c(a) |
| vp | a<m, z<c(y), c(a)<z |
| d2 | a=m, z<m, c(q)=m |
| d1 | a=m, z<c(q)<m |
| d0 | a=m, z<m, c(q)<=z |
| e2 | a<m, c(y)<z, c(a)<z<m, c(q)=m |
| e0 | a<m, c(y)<z, c(a)<z<m, c(q)<=z |

Allowed steps (id = no new letter), with the change of r in parentheses:

    s0: N,id->s0 (+1); N,R->d2 (0); J,id->s1 (0); J,R->vm (-1)
    s1: N,id->s0 (+1); N,R->d0 (+1); J,id->s1 (0); J,R->vp (0)
    vm: N,R->d1 (+1); J,R->vm (0)
    vp: N,R->d0 (+1); J,R->vp (0)
    d2: N,R->d2 (0); J,id->s1 (0); J,L->e2 (0); J,R->vm (-1)
    d1: N,R->d2 (0); J,id->s1 (0); J,L->e0 (0); J,R->vm (-1)
    d0: N,id->s0 (+1); N,L->d0 (+1); N,R->d2 (0); J,id->s1 (0); J,L->e0 (0); J,R->vm (-1)
    e2: N,R->d0 (+1); J,id->s1 (0); J,L->e2 (0); J,R->vp (0)
    e0: N,id->s0 (+1); N,L->d0 (+1); N,R->d0 (+1); J,id->s1 (0); J,L->e0 (0); J,R->vp (0)

Each entry follows from the values c'(m), c'(m+1): for id they are z, m+1; for R they are m+1, z; for L they are z, m, with the value m elsewhere raised to m+1. A step other than R leaves the order on the first m positions unchanged, so it needs the last edge to be increasing, and, with N, needs (C) for the last block; R repairs both, because it puts the largest value at position m. The number r changes by +1 for N and by -1 when R is applied while a=m (the block-first position m then gets a larger value than its successor). A pair satisfies (E) and (C) fully iff its state is s0, s1, d0 or e0.

The start is s0 with r=1 at n=1. The resulting numbers |Lev_n| = 1, 2, 6, 24, 99, 400, 1590, 6277, ... and record totals 1, 3, 11, 50, 238, 1105, 4984, 22032, ... agree with enumeration from the literal definitions (`check_defs.py`, n <= 6) and with a separate enumeration of pairs (c,I) up to n=18 (compared up to n=12).

**Step 5 (potential).** Let N_t(k), R_t(k) be the number of pairs in state t and the sum of r over them at size n=k+1. Put, for t in the order s0,s1,vm,vp,d2,d1,d0,e2,e0,

    kappa = (0, -22189, -39473, -32792, -16923, -26971, -8043, -26971, -21850).

*Claim:* for k >= 11 and all t, 20000 R_t(k) <= (7499 k + 400000 + kappa_t) N_t(k).

For k=11 this is a finite computation. For the induction, the difference P_t(k) of the two sides satisfies

    P_t(k+1) = sum over steps s->t of P_s(k) + F_t(N(k)),
    F_t(N) = sum over steps s->t of (7499 + kappa_t - kappa_s - 20000 delta) N_s,

delta being the change of r. Some coefficients of F_t are negative, but N(k) = M^11 N(k-11) with M the 9x9 transition matrix, and all 81 coefficients of F_t(M^11 x) in x are nonnegative (`cert.py`). So F_t(N(k)) >= 0 and the claim follows.

Summing over the accepting states, where kappa_t <= 0, gives E[rec(w)] <= (7499 k + 400000)/20000 with n = k+1. By Step 1

    E[FS(u,v)] >= 2(k+1) - (7499 k + 400000)/10000 = 1.2501 k - 38,   k = n-1 >= 11.

Hence E[FS(u,v)] - (5/4) n >= 0.0001 n - 39.2501, which is unbounded. QED

## Remarks

- The dominant eigenvalue of M is 3.940129..., and the Perron-Frobenius computation gives mean record density 0.3749033119... instead of 3/8 (numerical value), so E[FS]/n has lower limit at least 1.2501933.... We do not prove a matching upper bound for E[FS].
- At n = 500 the excess over (5/4)n coming from the slope is about 0.1, which explains why Monte Carlo experiments could not see it.
- Lean conventions: S_n is the set of permutations of the natural numbers fixing every i >= n, indices start from 0, the length is the number of inversions, and the expectation is the sum over all pairs in Lev_n x Lev_n divided by |Lev_n|^2.

## Prior art

No settlement found. Searched: GitHub, the public trackers available to us, and the web (extracts only). The authors' Lean repository rhodges-math/schubert-forward-stability only states the conjecture. Not searchable from our machine: Zenodo, the Palomar registry, Semantic Scholar, live arXiv; some GitHub issue searches were cut short by a rate limit.

## Files

`solution.lean` (accepted proof), `check_defs.py` (literal definitions, n <= 6), `auto.py` (automaton found from the pairs), `cert.py` (matrix, constants, sign check), `explore.py` (early exploration).

## References

- arXiv:2604.02964 (the paper); its reference [7] (Hardt-Wallach) for formula (1.2); Gao-Hodges-Yong, *Levi-spherical Schubert varieties*, for the criterion defining Lev_n. The last two were not opened; they are used as quoted in the paper.
