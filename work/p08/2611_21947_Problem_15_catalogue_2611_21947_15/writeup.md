# Lassak's capability conjecture in dimension 3 is false

**Source.** Problem 15 of "Banach-Mazur distance and related methods of comparing convex bodies", arXiv:2611.21947. The paper says it was stated as a conjecture by Lassak (p. 375 of its reference [162]). We read the survey, not Lassak's original paper.

**Definitions.** For a convex body C and a centrally symmetric convex body M in E^n,

d(C,M) = inf { λ : M ⊂ a(C) ⊂ h_λ(M) },

where a is affine and h_λ is the homothety of ratio λ > 0 whose center is the center of M. Further, ξ_M = sup_C d(C,M).

**Question.** Is ξ_M = 3 for every centrally symmetric convex body M in E^3?

**Verdict: no.** Let g1 = e1, g2 = e2, g3 = e3, g4 = (2,2,2) and M = conv(±g1, ±g2, ±g3, ±g4). Let T be a tetrahedron.

**Theorem.** d(T,M) > 3, hence ξ_M > 3.

The negation of the statement is proved in Lean 4 with Mathlib in `solution.lean`. The checker accepted it, and it uses only the axioms propext, Classical.choice and Quot.sound.

Consequence: max d(C,M) > 3 for n = 3, a lower estimate better than n, which is one of the minimal requests of Problem 14 in that dimension. The Lean file contains this inequality inside the proof but does not state it as a separate theorem. No explicit gap above 3 is proved.

## Proof

**Step 1: the infimum is attained.** Admissible pairs with λ ≤ 4 are encoded by the barycentric coordinates of the points ±g_i in a(T) and by the coefficients writing each vertex of a(T) as λ Σ a_i g_i with Σ|a_i| ≤ 1. This is a compact set defined by closed conditions, so λ attains its minimum on it. It therefore suffices to exclude M ⊂ T ⊂ λM with λ ≤ 3, where T is now a tetrahedron with vertices v_1,...,v_4 and M has center 0.

**Step 2: the case λ ≤ 3 is rigid.** Write the barycentric coordinates of T as b_j(x) = c_j + y_j(x) with y_j linear, so that Σ c_j = 1 and Σ y_j = 0.

- M = -M ⊂ T gives |y_j| ≤ c_j on M.
- v_j ∈ λM gives 1 - c_j = y_j(v_j) ≤ λ c_j ≤ 3c_j, so c_j ≥ 1/4.
- As Σ c_j = 1, every c_j = 1/4. Hence y_j(v_k) = δ_jk - 1/4 and |y_j| ≤ 1/4 on M.

**Step 3: cube and octahedron.** Let σ_1 = (1,1,1), σ_2 = (1,-1,-1), σ_3 = (-1,1,-1), σ_4 = (-1,-1,1). Consider the linear map x ↦ Σ_j y_j(x) σ_j.

- Since Σ y_j = 0, the scalar product of σ_j with the image of x is 4y_j(x). So the image of M lies in {|σ_j·x| ≤ 1 for all j}, which is the octahedron O = {|x|+|y|+|z| ≤ 1}.
- The image of v_j is σ_j, so the image of M contains σ_j/3, because v_j ∈ 3M.

Write g_i again for the images. We must exclude this situation:

> (*) g_1,...,g_4 ∈ O, 2g_1 + 2g_2 + 2g_3 - g_4 = 0, and conv(±g_i) contains the centers ±σ_j/3 of all eight facets of O.

**Step 4: the equations in one facet.** Fix j and write σ_j/3 = Σ_i a_i g_i with Σ|a_i| ≤ 1. Since σ_j·(σ_j/3) = 1, equality holds throughout:

- Σ|a_i| = 1;
- if a_i ≠ 0, then sgn(a_i) g_i lies in the facet of O with normal σ_j. In particular the absolute coordinates of g_i sum to 1, and the nonzero coordinates of g_i have the signs of σ_j, up to one common sign;
- Σ_i |a_i||g_ik| = 1/3 for each coordinate k.

Call g_i *active* at j if it lies on the boundary of O and its sign pattern is compatible with ±σ_j in this way. Then:

- (cover) for each j and k, some g_i active at j has g_ik ≠ 0;
- (single) if g_i is the only active point at j with a nonzero l-th coordinate, and also the only one with a nonzero m-th coordinate, then |g_il| = |g_im| ≠ 0;
- (double) if g_i and g_q are the only active points at j, only g_i has a nonzero l-th coordinate and only g_q has a nonzero k-th coordinate, then 1/|g_il| + 1/|g_qk| = 3.

**Step 5: seven cases.** Give each point on the boundary of O its sign pattern in {0,1,-1}^3, and give interior points the pattern 0. There are 27^4 quadruples of patterns. An exhaustive check (`patterns.py`; in Lean a kernel computation over the 14 patterns up to sign) shows that each quadruple satisfying (cover) falls into at least one of the cases below. Let c = (2,2,2,-1) be the coefficients of the relation, so 1 ≤ |c_i| ≤ 2, with |c_i| = 1 for only one i.

1. *Three of the points have k-th coordinate 0.* By the relation so does the fourth, against (cover).
2. *Three points are ±e_1, ±e_2, ±e_3.* Let p be the fourth point, with coefficient c'. The relation gives |c_i| = |c'||p_k| for the three pairs. Summing, 3 ≤ |c'|(|p_1|+|p_2|+|p_3|) ≤ 2, a contradiction.
3. *(single) applies to every point and all three coordinates.* Then all |g_ik| = 1/3, and the first coordinate of the relation gives ±2±2±2±1 = 0, impossible by parity.
4. *There are coordinates l ≠ m, a sign ε and one point g_i with g_im = εg_il ≠ 0 by (single), while every other point has g_m = -εg_l by (single) or has both coordinates zero.* Adding ε times the m-th coordinate of the relation to the l-th leaves 2c_i g_il = 0, a contradiction.
5. *One point is ±e_k, and two points have k-th coordinate 0 and satisfy (single) for the other two coordinates l, m with opposite relative signs.* These two are edge midpoints, with coordinates ±1/2. Let c_0 be the coefficient of ±e_k, c_1 and c_2 those of the midpoints, and p, c' the fourth point and its coefficient. The relation gives |c_0| = |c'||p_k| and max(|c_1|,|c_2|) ≤ |c'|(|p_l|+|p_m|). At least one of |c_1|, |c_2| equals 2, so 1 + 2 ≤ |c'| ≤ 2, a contradiction.
6. *Two points g_1', g_2' have k-th coordinate 0, the other two g_3', g_4' have l-th coordinate 0, and (double) holds for the pairs (1',3'), (2',3'), (1',4').* Then |g'_1l| = |g'_2l| and |g'_3k| = |g'_4k|. The l-th and k-th coordinates of the relation give |c_1'| = |c_2'| and |c_3'| = |c_4'|. This is impossible, since exactly one |c_i| is 1.
7. *Three points have zero first, second and third coordinate respectively, and (double) holds for each pair.* Adding the three equations gives a sum of six reciprocals equal to 9. Grouped by point, each point contributes 1/u + 1/(1-u) ≥ 4, so the sum is at least 12, a contradiction.

So (*) is impossible and d(T,M) > 3. ∎

## Verification

- `solution.lean`: definitions of convex body, center, admissible ratio, d(C,M) and ξ_M (with values in [0,∞], so no junk value enters), then `Statement` and `theorem solution : ¬ Statement`. Checker result: PASS, id `own_arXiv_2611_21947_Problem_15_ee9475ac`.
- `patterns.py`: the finite check of Step 5 over all 27^4 patterns. No quadruple is left over.
- `numeric.py`: a numerical minimization, not part of the proof. For this M it gives about 3.2039. This is a local-search value, so rigorously it is not a bound in either direction.

## What remains open here

- The exact values of d(T,M) and ξ_M for this M, and the maximum in Problem 14.
- Which bodies M in E^3 have ξ_M = 3.

## Prior art

We searched GitHub, public trackers and the web and found no earlier solution. Several GitHub phrase searches were cut off by rate limits. Zenodo, the Palomar registry and Semantic Scholar could not be opened from this machine. A GitHub pull request that treats another question of the same survey (s66lem/conjectures, PR 4) concerns the centroid distance of a pentagon and a triangle, judging by its title.

## References

- Banach-Mazur distance and related methods of comparing convex bodies, arXiv:2611.21947, Section 5, Problems 14 and 15.
- Reference [162] of that survey (Lassak), the origin of the conjecture as cited there; not consulted directly.
