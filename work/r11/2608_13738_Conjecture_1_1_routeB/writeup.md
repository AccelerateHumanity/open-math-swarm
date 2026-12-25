# d((A+A)/2) <= d(A)/2 for compact plane sets

**Source.** M. Meyer, *Norm rigidity and equality cases for the Dyn-Farkhi inequality*, arXiv:2608.13738, Conjecture 1.1.

**Statement.** For nonempty S in R^2 let d(S) = sup_{x in conv S} inf_{s in S} |x-s| (Euclidean norm). If A in R^2 is compact and not convex, then d((A+A)/2) <= d(A)/2.

**Verdict.** True; complete proof below. The Lean 4 / Mathlib proof `solution.lean` was accepted by the checker (id `own_arXiv_2608_13738_Conjecture_1_1_a9fbaecc`; axioms propext, Classical.choice, Quot.sound only). The same argument gives the R^n version in section 2, which is proved here on paper but not formalized.

## 1. Proof in the plane

Let A be nonempty and compact, D = d(A), and x in conv((A+A)/2) = conv A. Translate so that x = 0. Every point of conv A is within D of A, since A is compact. We find u, w in A with |u+w| <= D. Then (u+w)/2 is within D/2 of x, which is the claim.

**Choice of a triple.** By Caratheodory, the set P of pairs (l, v) with v = (v1,v2,v3) in A^3, l_i >= 0, sum l_i = 1 and sum l_i v_i = 0 is nonempty (points may be repeated). It is compact. Choose (l, v) in P maximizing

    G(v) = v1.v2 + v2.v3 + v3.v1.

**Case 1: some l_i >= 1/2.** Then -v_i = (2l_i - 1)v_i + sum_{j != i} 2 l_j v_j is a convex combination of points of A, so some e in A has |-v_i - e| <= D, that is |v_i + e| <= D.

**Case 2: all l_i < 1/2.** Put z = v1+v2+v3 = sum (1-2l_i) v_i. The coefficients are positive with sum 3-2 = 1, so z is in conv A. Take e in A with |z-e| <= D.

* If |z-v_i| <= |z-e| for some i, the other two vertices have sum z-v_i, of norm at most D. Done.
* Otherwise |z-e| < |z-v_i| for every i. This is impossible, by the following two facts.

  *Exchange.* For some i, 0 is still a convex combination of the triple in which v_i is replaced by e. The four vectors (v_i,1), (e,1) in R^3 are linearly dependent, so there is a nontrivial relation nu e + sum mu_i v_i = 0, nu + sum mu_i = 0, and we may take nu >= 0. Then some mu_i < 0: otherwise nu and all mu_i would vanish. Let t be the minimum of l_i/(-mu_i) over the i with mu_i < 0, attained at i. Then 0 = t nu e + sum_j (l_j + t mu_j) v_j has nonnegative coefficients with sum 1, and the coefficient of v_i is 0.

  *G increases.* Replacing v_i by e changes G by (e-v_i).(sum_{j != i} v_j) = (e-v_i).(z-v_i). Now |z-e|^2 < |z-v_i|^2 says |e-v_i|^2 < 2 (e-v_i).(z-v_i), so the change is positive.

  This contradicts the maximality of G. QED

Nonconvexity is used only to exclude the empty set. The constant is attained by A = {-u, u} with |u| = 1: d(A) = 1 and d((A+A)/2) = 1/2.

**Where earlier arguments stop.** Subdividing a triangle at a point e near z is a descent only when e lies inside the triangle; for e outside, neither area nor the Delaunay condition is monotone. The functional G handles every position of e.

## 2. The same argument in R^n

Write A(n) = (A+...+A)/n (n summands). Van Hintum (arXiv:2606.10815) proved d(A(n)) <= (1 - (n-1)/(n(2n-1))) d(A) and wrote that it would be interesting to know whether the factor can be 1 - 1/n.

**Theorem.** If n >= 2 and A in R^n is nonempty and compact, then d(A(n)) <= (1 - 1/n) d(A).

*Proof.* Let x = 0 in conv A and D = d(A). Among all v in A^{n+1} having 0 as a convex combination sum l_i v_i, choose one (compactness) maximizing G(v) = sum_{i<j} v_i.v_j. Put k_i = floor(n l_i) and j = sum k_i, so 0 <= j <= n.

* j = n: then k_i = n l_i for all i, and 0 = (1/n) sum k_i v_i is in A(n).
* 1 <= j <= n-1: q = sum (n l_i - k_i) v_i/(n-j) is in conv A; take e in A with |q-e| <= D. The point (sum k_i v_i + (n-j)e)/n is in A(n) and equals (n-j)(e-q)/n, of norm at most (n-1)D/n.
* j = 0: all l_i < 1/n, so z = sum v_i = sum (1-n l_i) v_i has positive coefficients with sum n+1-n = 1, and z is in conv A. Take e in A with |z-e| <= D. If |z-v_i| <= |z-e| for some i, the other n vertices give a point of A(n) of norm |z-v_i|/n <= D/n <= (n-1)D/n. Otherwise e is strictly closer to z than every v_i. The exchange step (n+2 vectors in R^{n+1}) and the identity for the change of G hold verbatim and contradict maximality. QED

For n = 2 this is section 1. No sharpness is claimed for n >= 3. The theorem has not been formalized, and I found no earlier proof of it, with the search limits stated below.

## 3. Numerical check

`check.py` draws random finite sets in dimensions 2, 3 and 4 with a random point of the hull, computes the maximizer of G by enumeration, and asserts the bound that each case of the proof gives. In 12000 trials there was no failure; trials with j = n are skipped. The j = 0 case occurred 931, 131 and 14 times in dimensions 2, 3 and 4, so the dimension 4 evidence for that case is thin.

## 4. Prior art and what was not searched

Meyer: d((A+A)/2) < d(A)/sqrt 2 in the plane. Van Hintum: factor 5/6 for n = 2. Web searches and the local tracker copy showed no proof of the conjecture. Some GitHub queries were refused by the rate limit, and Zenodo, Palomar and Semantic Scholar were not reachable, so these were not (fully) searched. Two other agents of this project worked on the statement in parallel (folders routeA and routeC); route C independently found essentially the same proof and its Lean file was accepted shortly after this one. This proof and its first Lean draft were written before either folder was opened.

arXiv:2611.32879 (Fradelizi, Manui, Meyer, Szusterman, Zvavitch, November 2026) cites the source; its planar Theorem 4 is about L_p-sums with p > 1 and does not cover the Minkowski sum. Only its opening pages (up to Theorem 5) were read, and the rest was searched for names.

## References

1. M. Meyer, arXiv:2608.13738.
2. P. van Hintum, arXiv:2606.10815.
3. M. Meyer, The Dyn-Farkhi conjecture and the convex hull of a sumset in two dimensions, Proc. AMS 153 (2025), arXiv:2407.07033 (cited through [1]; not read).
4. M. Fradelizi, A. Manui, M. Meyer, M. Szusterman, A. Zvavitch, Convexification effects of L_p-sums, arXiv:2611.32879.
