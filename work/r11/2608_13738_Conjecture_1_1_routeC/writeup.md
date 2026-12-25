# d((A+A)/2) <= d(A)/2 for compact plane sets (route C)

**Source.** M. Meyer, *Norm rigidity and equality cases for the Dyn-Farkhi inequality*, arXiv:2608.13738, Conjecture 1.1.

**Statement.** Let d(S) = d_H(S, conv S) = sup_{x in conv S} inf_{s in S} |x-s| (Euclidean). For every nonconvex compact A in R^2, d((A+A)/2) <= d(A)/2.

**Verdict.** The conjecture is true. **This folder is a duplicate**: route B of this project proved it by essentially the same argument, and its Lean proof was accepted 91 seconds earlier (18:21:30 UTC against 18:23:01 UTC, 25 December 2026). Route B: `own_arXiv_2608_13738_Conjecture_1_1_a9fbaecc`. Here: `own_arXiv_2608_13738_Conjecture_1_1_df735a2d` (`solution.lean`; axioms propext, Classical.choice, Quot.sound). The proof here was found and formalized before route B's files were read. The two Lean statements differ only in how d is written: route B uses the sup-inf formula, this file uses `Metric.hausdorffDist S (convexHull ℝ S)` and proves `d_eq_iSup`, the equality with the sup-inf formula for nonempty compact S.

## Proof

Let r = d(A), and x in conv((A+A)/2), which lies in conv A. Translate so that x = 0. By compactness every point of conv A is within r of a point of A. It is enough to find p, q in A with |p+q| <= r.

By Caratheodory, 0 is a convex combination of three (possibly equal) points of A. The set of pairs (weights, triple) with this property is compact, so choose a, b, c in A and weights with 0 = l1 a + l2 b + l3 c that maximize F(a,b,c) = a.b + b.c + a.c.

1. Some weight exceeds 1/2, say l1 > 1/2. Then -a = (2 l1 - 1) a + 2 l2 b + 2 l3 c is in conv A. Take e in A with |-a-e| <= r; then |a+e| <= r.
2. All weights are at most 1/2. Then z = a+b+c = sum (1-2 l_i) v_i (coefficients nonnegative with sum 1) is in conv A. Take e in A with |z-e| <= r.
   *Exchange:* for any e in the plane, 0 is a convex combination of e and two of a, b, c. Indeed a-e, b-e, c-e are linearly dependent; choose the sign of a relation sum s_i (v_i - e) = 0 so that sum s_i <= 0. Then some s_i < 0, and moving the weights l_i + t s_i, with weight -t sum s_i on e, until the first l_i + t s_i vanishes gives the claim.
   Say e replaces a (the other cases are the same). By maximality (b+c).(e-a) = F(e,b,c) - F(a,b,c) <= 0. Hence r^2 >= |z-e|^2 = |(b+c)-(e-a)|^2 >= |b+c|^2 + |e-a|^2 >= |b+c|^2, so p = b, q = c work. QED

The constant is attained by two points. Nonconvexity is used only to exclude the empty set.

## Check

`check.py`: 20000 random instances (3 to 8 points, random x). At the maximizing triple, min |a+b-2x| never exceeded the distance from the point y of conv A used in the proof to A (largest difference 1e-15, rounding).

## Prior art

No earlier proof found by web search, the local tracker copy or the GitHub queries that were answered. arXiv:2611.32879 (Fradelizi, Manui, Meyer, Szusterman, Zvavitch) cites the source, but its planar Theorem 4 concerns L_p-sums with p > 1 and does not cover this case; only its introduction and part of Section 4 were read. Some GitHub queries were refused by the rate limit. Zenodo, Palomar and Semantic Scholar were not reachable and were not searched.

## References

1. M. Meyer, arXiv:2608.13738.
2. P. van Hintum, arXiv:2606.10815 (factor 5/6 for n = 2).
3. M. Fradelizi, A. Manui, M. Meyer, M. Szusterman, A. Zvavitch, arXiv:2611.32879.
