# Erdos1087.erdos_1087: correctness check of the partial claim

Verdict: NOT refuted. The reduction holds. It does not prove or disprove erdos_1087.

## Steps checked
- Lean definitions read (1087.lean, Geometry/Metric.lean). `distinctDistances` is the card of the image of dist over offDiag;
  dist is symmetric, so it is < 6 on a 4-set iff two of the 6 unordered pairs have equal length. `f` is a sSup of a nonempty bounded set.
- Lower bound (n-3) I3/4 <= degenerateCount: count (isosceles triple, extra point); each 4-set is hit at most 4 times. Correct.
- Upper bound: two equal pairs in a 4-set share a point (gives an isosceles triple, at most (n-3) I3 4-sets) or are disjoint
  (4-set is the union of an unordered equal-length pair, at most sum_d C(m_d,2)). Correct.
- Collinear isosceles triples are determined by their endpoints, so there are at most C(n,2). Correct.
- Guth-Katz, arXiv 1011.4105 text read: Prop. 2.2 gives |Q(P)| <~ N^3 log N for ordered quadruples, which dominates sum_d C(m_d,2).
- Equivalence: both directions follow from the sandwich after taking maxima (divide by n-3; n^3 log n = O(n^(3+eps))). Correct.
- Exponent: (11e-3)/(5e-1) = 2.136465, so f(n) = O(n^(3.13647+eps)), and hence O(n^3.137). Below 7/2. Correct.

## Independent computation
Own script, work/q10/scratch/verify/c1087.py: both inequalities and the midpoint bound hold on 3000 random integer point sets
(n <= 12), the k x k grids for k = 2..5, and 20 equally spaced collinear points (exact integer squared distances).

## Caveats (not flaws in the argument)
- Pach-Tardos was not opened. A search extract of the Springer record gives an exponent "roughly 2.136" in terms of e, but not
  the formula. arXiv 2606.05841 (passages read with grep) cites it as O(|P|^2.137), which by itself supports consequence 2.
- No source reached confirms that the isosceles n^(2+o(1)) question is due to Erdos and Purdy, or that it is still open. That
  attribution and status are unverified; the mathematical equivalence does not depend on them.
- Not opened: erdosproblems.com, Palomar, Zenodo, Erdos-Purdy 1971, Pach-Tardos 2002. GitHub search was rate limited here, so
  the statement about PR 5859 was not checked.
- The sources reached show no earlier resolution of erdos_1087. This is weak evidence.
