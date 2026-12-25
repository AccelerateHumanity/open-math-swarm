> **Already settled elsewhere** (found in a second search; this replaces any statement below that no earlier solution is known).
> Question 10.6 is answered in Z. He, 'Exact nilpotency index of somewhere-to-below shuffle commutators', Zenodo record 24859684, 5 Dec 2026, with the same formula 1+min{j-i, ceil((n-j)/2)}. Only search extracts were seen; Zenodo is blocked here, so the proof was not checked. The argument in this folder was found independently, but must not be presented as the first.

# Optimal exponents for commutators of somewhere-to-below shuffles

**Source.** D. Grinberg, *Commutator nilpotency for somewhere-to-below shuffles*, arXiv:2309.05340v2, Question 10.6 and the conjectured answer stated with it.

**Statement.** In Z[S_n] let t_l = cyc_l + cyc_{l,l+1} + ... + cyc_{l,...,n}. For 1 <= i < j <= n the smallest m in N with [t_i,t_j]^m = 0 is min{ j-i+1, ceil((n-j)/2)+1 }.

**Verdict.** True. The upper bound is in the paper (Corollaries 8.18 and 9.11). The lower bound, open there and verified by the author for n <= 12, is proved below. Statement and both bounds are formalized in `solution.lean`, accepted by the checker as `own_arXiv_2309_05340_Question_10_6_cc74bf47` (axioms: propext, Classical.choice, Quot.sound).

## Proof of the lower bound

Put q = n-j+1 and r = min(j-i, floor(q/2)). As floor(q/2) = ceil((n-j)/2), we must show [t_i,t_j]^r != 0.

**Words.** Let v = v_1...v_n be a word with integer letters. For l <= k let mv_{l,k} v be v with the letter at place l taken out and reinserted at place k. Fix letters w_1,...,w_n and attach to a permutation g the word (w_{g(1)},...,w_{g(n)}). Right multiplication of g by cyc_{l,...,k} changes this word by mv_{l,k}. For a function H on words put (R_l H)(v) = sum_{k=l}^n H(mv_{l,k} v). If H also denotes the linear extension to Z[S_n] of g -> H(word of g), then H(x t_l) = (R_l H)(x), hence

  H(x [t_i,t_j]) = ((R_i R_j - R_j R_i) H)(x).   (1)

**Functionals.** For 0 <= s <= r and an offset o let

  P^o_s(v) = prod_{m=0}^{s-1} (v_{o+2m} - v_{o+2m+1}),  U_s(v) = prod_{l=j-r+s}^{j-1} v_l,  F_s = U_s P^j_s.

**Lemma 1.** If l <= o and o+2s <= n+1, then sum_{k=o}^n P^o_s(mv_{l,k} v) = (n+1-o-2s) P^{o+1}_s(v).

*Proof.* For k >= o+2s all the places o,...,o+2s-1 carry the letters of v shifted by one, so each of these n+1-o-2s terms is P^{o+1}_s(v). The other k come in pairs k = o+2m, o+2m+1 with m < s. In both terms of a pair the factors with index other than m agree (the letters before are shifted, those after are not). The m-th factor is v_l - v_{o+2m+1} for the first and v_{o+2m+1} - v_l for the second. The two terms cancel. QED

**Lemma 2.** For 0 <= s < r,

  (R_i R_j - R_j R_i) F_s = (q-2s)(q-2s-1) F_{s+1}.

*Proof.* Moves mv_{j,k} do not touch places < j, so Lemma 1 with l = o = j gives R_j F_s = (q-2s) K with K = U_s P^{j+1}_s.

Split R_i into the terms with k < j and those with k >= j. For k < j, mv_{i,k} commutes with every mv_{j,k'}, so these terms cancel in the commutator. For k >= j, mv_{i,k} v = mv_{j,k}(mv_{i,j} v). Therefore, with H = R_j F_s = (q-2s)K,

  ((R_i R_j - R_j R_i) F_s)(v) = (R_j H)(mv_{i,j} v) - sum_{k=j}^n H(mv_{i,j} mv_{j,k} v).   (2)

The word z = mv_{i,j} y has z_l = y_{l+1} for i <= l < j, z_j = y_i, and z_l = y_l for l > j. As r <= j-i, all places in U_s are >= i, and as s < r the product U_s is not empty. So U_s(z) = U_{s+1}(y) y_j.

*First term of (2), without the factor q-2s.* Here U_s(z) = U_{s+1}(v) v_j for z = mv_{i,j} v, and it is constant under the moves mv_{j,k}. The term k = j gives P^{j+1}_s(v). The terms k > j give (q-1-2s) P^{j+2}_s(v) by Lemma 1 with l = j, o = j+1. Total: U_{s+1}(v) v_j [ P^{j+1}_s(v) + (q-1-2s) P^{j+2}_s(v) ].

*Second term, without the factor q-2s.* With y = mv_{j,k} v we get U_{s+1}(v) y_j P^{j+1}_s(y), where y_j = v_j for k = j and y_j = v_{j+1} for k > j. Total, again by Lemma 1: U_{s+1}(v) [ v_j P^{j+1}_s(v) + v_{j+1} (q-1-2s) P^{j+2}_s(v) ].

The difference is (q-1-2s) U_{s+1}(v) (v_j - v_{j+1}) P^{j+2}_s(v) = (q-1-2s) F_{s+1}(v). QED

**Conclusion.** Applying (1) and Lemma 2 r times to x = 1,

  F_0([t_i,t_j]^r) = q(q-1)(q-2)...(q-2r+1) * F_r(1).

As 2r <= q the coefficient is a nonzero integer. U_r is an empty product, so F_r(1) = prod_{m<r}(w_{j+2m} - w_{j+2m+1}), which is 1 for the letters w_{j+2m} = 1 and all other w_x = 0. Hence [t_i,t_j]^r != 0. QED

The same formula shows that [t_i,t_j]^r is nonzero over any commutative ring in which q!/(q-2r)! is not zero.

## Upper bound

This is Corollaries 8.18 and 9.11 of the paper. The formal proof does not transcribe them. It uses the section `Core` (nilpotency for a general Hecke parameter q) written in this project for Conjecture 10.7 of the same paper, specialized to q = 1.

## Checks

* `solution.lean`: complete formal proof of the statement, `IsLeast {m | [t_i,t_j]^m = 0} (min ...)`, for all n and i < j.
* `explore.py`: nilpotency index on word modules. Words with r equal marked letters already attain the bound (all n <= 12).
* `verify.py`: independent check of the closed formula for F_0([t_1,t_j]^r) for all 2 <= j <= n <= 16.

## Prior art

Searched: GitHub and trackers through `prior.py` (some GitHub searches hit rate limits), several web searches, and a text search of arXiv:2508.00752. Nothing settles the optimality. Not reachable from this machine: Zenodo, the Palomar registry, Semantic Scholar.

## References

* D. Grinberg, arXiv:2309.05340.
* D. Grinberg, N. Lafreniere, *The one-sided cycle shuffles in the symmetric group algebra*, arXiv:2212.06274 (background, not read here).
* arXiv:2508.00752 (representation theory of these shuffles, text search only).
