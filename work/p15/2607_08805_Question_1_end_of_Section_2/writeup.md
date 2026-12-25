# Index unstable 3-subsets of Z_n: Question 1 of arXiv:2607.08805 has an affirmative answer

**Source.** M.H. Hooshmand, *Subindices and subfactors of Z_n and k-index stability of finite groups*, arXiv:2607.08805v2, Question 1 (end of Section 2).

**Question.** Let n > 11 be composite. Is it true that #{index unstable 3-subsets of Z_n} >= n phi(n)(n-2)/6 ?

**Verdict.** Yes. The full statement is proved in Lean 4 with Mathlib (`solution.lean`, checker id `own_arXiv_2607_08805_Question_1_8b54f955`, axioms propext, Classical.choice, Quot.sound only). The proof is computer-assisted: it uses a finite certificate (listed below) that the Lean kernel checks.

**Definitions.** B is a subfactor relative to A if (A-A) ∩ (B-B) = {0} and (A-A)+B = Z_n; equivalently B is inclusion-maximal among the sets with A+B direct. A is index unstable if two subfactors have different sizes. With D = A-A, call B *independent* if x-y ∈ D, x,y ∈ B implies x = y. Subfactors are exactly the maximal independent sets.

## 1. Exchange lemma

Let S, R, T ⊆ Z_n with S∪R and S∪T independent, S∩T = ∅, |R| < |T|, and T + D ⊆ (S∪R) + D. Then A is index unstable.

*Proof.* Extend S∪R to a maximal independent set M and put M' = (M \ R) ∪ T. Suppose m ∈ M\R, q ∈ T and m-q ∈ D. Then m ∈ T+D, so m-x ∈ D for some x ∈ S∪R ⊆ M, hence m = x. As m ∉ R, m ∈ S, and independence of S∪T gives m = q; but then q ∈ S∩T, impossible. So M' is independent and M\R is disjoint from T, whence |M'| >= |M|-|R|+|T| > |M|. A maximal independent set containing M' is larger than M. ∎

## 2. Sets with a unit difference, n > 28

**Proposition.** If n > 28, p is a unit of Z_n and q ≠ 0, p, then {a, a+p, a+q} is index unstable for every a.

Write a lattice point (x,y) ∈ Z² for the element xp+yq. Then D is the image of E = {(0,0), ±(1,0), ±(0,1), ±(1,-1)}. Say that v *vanishes* if xp+yq = 0. If v and w both vanish, then det(v,w)·p = 0, so n | det(v,w) because p is a unit; hence 0 < |det(v,w)| <= 28 is impossible.

For lattice sets S, R, T let Bad(S,R,T) be the set of x-y-e, for x ≠ y both in S∪R or both in S∪T, and e ∈ E. If no bad vector vanishes, S∪R and S∪T are independent, and their points have distinct images. The certificate is the list below of vectors v with triples (S,R,T). Each row was checked to satisfy:

* |R| < |T|, S∩T = ∅;
* each t+e (t ∈ T, e ∈ E) equals x+f+kv for some x ∈ S∪R, f ∈ E, k ∈ Z;
* every bad vector w satisfies 0 < |det(v,w)| <= 28, or ±w is (1,0), (0,1), (1,-1) or the v of an earlier row.

Go through the rows in order. (1,0), (0,1), (1,-1) do not vanish as p, q, p-q ≠ 0. If the v of a row vanishes and no earlier one does, then no bad vector of that row vanishes and the exchange lemma applies. Otherwise none of the listed v vanishes; then the last row, with v = 0, applies, since all its bad vectors are ± listed ones. ∎

The rows with thin relations have simple explanations. For (2,-1), i.e. q = 2p, points at 0,4,8,12 are exchanged for 0,3,6,9,12 (gaps 3 to 5 are allowed). For (3,-1), 0,6,12 is exchanged for 0,4,8,12. For (0,2), i.e. 2q = 0, 0,3,6 for 0,2,4,6. For (0,3), i.e. 3q = 0, one middle point is exchanged for three.

| v | S | R | T |
|---|---|---|---|
| (1,-2) | (0,0) (0,12) | (0,4) (0,8) | (0,3) (0,6) (0,9) |
| (1,1) | (0,0) (12,0) | (4,0) (8,0) | (3,0) (6,0) (9,0) |
| (2,-1) | (0,0) (12,0) | (4,0) (8,0) | (3,0) (6,0) (9,0) |
| (0,2) | (0,0) (6,0) | (3,0) | (2,0) (4,0) |
| (2,-2) | (0,0) (6,0) | (3,0) | (2,0) (4,0) |
| (2,0) | (0,0) (0,6) | (0,3) | (0,2) (0,4) |
| (1,-3) | (0,0) (0,12) | (0,6) | (0,4) (0,8) |
| (1,2) | (0,0) (6,0) | (3,0) | (2,0) (4,0) |
| (2,-3) | (0,0) (0,6) | (0,3) | (0,2) (0,4) |
| (2,1) | (0,0) (12,0) | (6,0) | (4,0) (8,0) |
| (3,-2) | (0,0) (6,0) | (3,0) | (2,0) (4,0) |
| (3,-1) | (0,0) (12,0) | (6,0) | (4,0) (8,0) |
| (0,3) | (0,0) (4,1) | (2,0) | (1,1) (2,2) (3,0) |
| (3,-3) | (0,0) (5,-1) | (2,0) | (2,-1) (4,-2) (3,0) |
| (3,0) | (0,0) (1,4) | (0,2) | (1,1) (2,2) (0,3) |
| (2,-4) | (-2,0) (0,2) (-1,-2) | (0,0) | (-1,1) (0,-1) |
| (2,2) | (-1,3) (2,0) (-2,2) | (0,0) | (-1,0) (0,1) |
| (4,-2) | (0,2) (-2,0) (2,1) | (0,0) | (-1,1) (1,0) |
| (1,-4) | (2,0) (-1,-2) (1,2) (-2,0) | (0,0) | (0,-1) (0,1) |
| (1,3) | (-2,2) (-1,3) (1,-3) (2,-2) | (0,0) | (0,-1) (0,1) |
| (3,-4) | (0,-2) (-2,0) (2,0) (0,2) | (0,0) | (1,-1) (-1,1) |
| (3,1) | (3,-1) (-3,1) (2,-2) (-2,2) | (0,0) | (1,0) (-1,0) |
| (4,-3) | (-2,3) (2,-3) (0,-2) (0,2) | (0,0) | (1,-1) (-1,1) |
| (4,-1) | (0,-2) (-2,2) (0,2) (2,-2) | (0,0) | (-1,0) (1,0) |
| (0,4) | (-1,-1) (1,1) (3,-2) (-3,2) | (0,0) | (-1,1) (1,-1) |
| (4,-4) | (1,-2) (-1,2) (2,1) (-2,-1) | (0,0) | (1,0) (-1,0) |
| (4,0) | (2,-3) (-3,1) (-1,-1) (-2,3) | (0,0) | (-1,1) (1,-1) |
| (2,-5) | (-2,1) (-2,3) (2,0) (3,-3) | (0,0) | (0,1) (1,-1) |
| (2,3) | (-3,0) (0,-2) (-2,2) (2,-1) | (0,0) | (-1,0) (0,1) |
| (3,-5) | (3,-2) (2,0) (-1,-1) (1,-3) | (0,0) | (1,-1) (0,1) |
| (3,2) | (2,0) (0,3) (1,-2) (-2,2) | (0,0) | (0,1) (-1,0) |
| (5,-3) | (2,-2) (0,2) (3,0) (-1,-1) | (0,0) | (-1,1) (1,0) |
| (5,-2) | (-3,2) (0,-2) (-2,-1) (-1,2) | (0,0) | (1,-1) (-1,0) |
| (1,-5) | (-2,0) (-1,-2) (1,-3) (2,-2) | (0,0) | (0,-1) (-1,1) |
| (5,-1) | (2,1) (3,-1) (2,-2) (0,2) | (0,0) | (1,0) (-1,1) |
| (0,5) | (-1,-2) (2,-1) (1,-3) (-2,1) | (0,0) | (0,1) (0,-1) |
| (5,0) | (1,-2) (3,-1) (-1,2) (-3,1) | (0,0) | (1,0) (-1,0) |
| (2,-6) | (2,0) (-2,2) (0,-2) (0,3) | (0,0) | (1,-1) (0,1) |
| (6,-2) | (0,-2) (2,0) (-3,0) (-2,2) | (0,0) | (-1,0) (1,-1) |
| (1,-6) | (-2,0) (1,-3) (-2,3) (2,-2) (1,1) | (0,0) | (-1,1) (0,-1) |
| (6,-1) | (0,-2) (-2,2) (1,1) (3,-2) (-3,1) | (0,0) | (1,-1) (-1,0) |
| (0,0) | (3,-1) (-2,0) (2,-2) (1,-3) (0,2) | (0,0) | (0,-1) (1,0) |

## 3. Counting

Let P be a set of pairs (p,q), p, q ≠ 0, p ≠ q, such that {a,a+p,a+q} is unstable for all a. Mapping (a,p,q) to {a,a+p,a+q} gives unstable 3-subsets. Since (a,p,q) is determined by the ordered triple (a,a+p,a+q), each 3-subset arises at most 6 times. So the number U of unstable 3-subsets satisfies 6U >= n|P|.

If all pairs with p a unit and q ≠ 0,p qualify, then |P| >= phi(n)(n-2), which is the claimed bound. This covers n > 28.

## 4. Composite n from 12 to 28

* n = 12, 16, 18, 20, 21, 22, 24, 25, 26, 27, 28: for every t = 2,...,n-1 the set {0,1,t} is unstable. `small.json` (also in `solution.lean`) gives for each a dominating independent set X and a larger independent set Y. Multiplying by a unit and translating covers all pairs with p a unit, and Section 3 applies.
* n = 14, 15: some {0,1,t} are stable (n = 14: t = 7, 8; n = 15: t = 3, 7, 9, 13), so pairs with non-unit p are counted too. There are 90 unstable ordered pairs (p,q) for n = 14 and 120 for n = 15, while phi(n)(n-2) = 72 and 104 are needed. (The exact counts are therefore U = 210 >= 168 and U = 300 >= 260.) The Lean file lists exactly 72 and 104 pairs with certificates.

These are all composite n with 12 <= n <= 28, so the answer is yes for every composite n > 11. ∎

## 5. Remarks and limits

* Section 2 holds for all n > 28, prime or not, so the inequality also holds for every prime n > 28. The Lean theorem states only the composite case, as in the question.
* No claim is made that the bound is sharp, or about 3-subsets with no unit difference beyond n = 14, 15.

## 6. Verification

* `solution.lean`: complete formal proof. `gen.py` builds it from `template.lean`, `cert.json`, `small.json`.
* `search.py` found the certificate (randomised search); `small.py` found the small-n data by exhaustive enumeration.
* `check.py` rechecks the certificate in Python independently of Lean, and tests directly that for each 29 <= n <= 70 and each t some row gives a valid exchange.
* `p3.cpp`: exploratory search only; not used in the proof.

## 7. Prior art

Web searches, the lookup of public trackers and the follow-up arXiv:2610.39463 (two-element subsets only) showed no earlier answer. Most GitHub queries were refused by rate limits, and Zenodo, the Palomar registry and Semantic Scholar could not be reached, so an earlier solution there cannot be excluded.

## References

* M.H. Hooshmand, arXiv:2607.08805.
* arXiv:2610.39463 (follow-up on two-element subsets).
