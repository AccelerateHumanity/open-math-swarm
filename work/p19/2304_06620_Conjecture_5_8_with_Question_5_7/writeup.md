# arXiv:2304.06620 (Karandikar, Dutta), Conjecture 5.8 with Question 5.7: computational verification only

**Verdict: no_progress.** I found no proof and no counterexample. The conjecture is verified by SAT for every e <= 60 and every p.

## Exact statement (from the paper, Section 5)
Question 5.7: let e >= p >= 2, and let 0 = C_0 < ... < C_p = e and 0 = R_0 < ... < R_p = e be integers, with C = {C_i} and R = {R_i}. Suppose that for every (i,j) with 0 <= i,j <= p, either
(i) C_i + R_j mod e lies in C ∩ R, or
(ii) C_i - R_j mod e lies in C, and R_j - C_i mod e lies in R.

Conjecture 5.8: if p is odd, then (a) C_i = R_i for all i and (b) C_i + R_{p-i} = e for all i. If p is even, at least one of (a), (b) holds.

**Reformulation, checked.** Reduce mod e. Then C' = C mod e and R' = R mod e are p-element subsets of Z/e that contain 0, because C_0 = 0 and C_p = e coincide mod e. Rows i = p and i = 0 give the same conditions. The hypothesis becomes: for all c in C' and r in R', either c+r is in C' ∩ R', or (c-r is in C' and r-c is in R'). Conclusion (a) is C' = R'. Conclusion (b) is R' = -C', since x -> e-x reverses the order of C. The brief's version is correct.

## What I did
* Exhaustive search over all pairs (C', R'), e <= 13, with C++ code (`s3.cpp`, since removed). It found no pair of equal size that breaks the conjecture.
  * The condition |C| = |R| is essential. Pairs of different sizes satisfying the hypothesis with C ≠ R and C ≠ -R occur for every e from 3 to 13, for example e=3, C={0,1}, R={0,1,2}.
* SAT search (`sat58.py`, CaDiCaL via python-sat, sequential-counter cardinality encoding), run for every e from 2 to 60 and all p together. It proves:
  * no pair of equal size has both C' ≠ R' and R' ≠ -C';
  * no pair of odd size has C' ≠ R' or R' ≠ -C'.
  * Outputs are in `sat58_27_60.txt`; e = 2..26 was run interactively with the same result.
* Encoding check (`sat58b.py test`): when only one of the two inequalities is required, the solver finds the expected even-size solutions. Examples: e=5, C=R={0,2,3,4}; e=8, C={0,7}, R={0,1}. So the encoding is not over-constrained.
* Single-set case C = R = S (Conjecture 5.10 with 0 in S):
  * `s1.py` lists all asymmetric solutions for e <= 16; every one has even size.
  * `gen.py` checks every finite abelian group listed (Z/15, 16, 18, 20, 21, 24; Z3², Z2×Z4, Z4², Z3×Z6, Z5², Z3×Z9, Z2²×Z4, Z3³, Z2×Z3², Z2×Z12). Every asymmetric solution S has even size. Its asymmetric part U = S \ (-S) is always a single coset of the stabiliser H = {h : S+h = S}. This is a structural conjecture that would imply the odd-size claim when e is odd; I could not prove it.
* Lemmas that fail (`s5.py`), so a proof must use something else: for u in U and s in S, none of s+u, -s-u, s±2u is always in S. Only s-u and u-s are always in S for s in U, and this is just the hypothesis applied within U.

## Uncertain / not done
No proof. I made no Lean formalisation, because there is no argument to formalise.

## Sources
* The paper's text (arXiv v1, local copy) was read.
* Prior art: cloud/prior.py found nothing, but its GitHub searches were rate-limited, and Zenodo, Semantic Scholar and Palomar were not searched (blocked).
* Web search found the published version (EJC 31(4) P4.38, 2024) and no resolution.
