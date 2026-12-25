# Problem 30 of arXiv:2611.21947: the answer is no (n = 3, a tetrahedron)

**Source.** "Banach-Mazur distance and related methods of comparing convex bodies", arXiv:2611.21947, Problem 30 (Section 7.4 material on "similar bodies", after Theorem 33).

**Statement.** Let R^n be the class of rectangular orthoplexes (polars of rectangular parallelotopes centred at 0, and translates of such polars). For a convex body C put
d(C) = inf { l > 0 : D ⊂ C ⊂ h_l(D), D in R^n, h_l a homothety of positive ratio l }. Is d(C) <= n for every n and every convex body C in E^n? (True for n = 2, Lassak.)

**Verdict.** No. Let T_ε be the tetrahedron with vertices
v1=(0,0,0), v2=(0,ε,0), v3=(1,0,ε), v4=(2,0,0).
**Theorem.** There is ε in (0,1] with d(T_ε) >= 3+ε. The proof is by compactness and gives no explicit ε.

**Lean.** `solution.lean` proves `¬ Statement`; accepted by the project's checker, id `own_arXiv_2611_21947_Problem_30_prob_rhomb_88461245`, axioms propext, Classical.choice, Quot.sound only.

## Proof

**1. Algebraic form.** Let D = q + conv{±w_1,±w_2,±w_3}, with w_i pairwise orthogonal, and D ⊂ T_ε ⊂ lD+t. Let λ_1..λ_4 be the barycentric coordinates of T_ε, a_ji the linear part of λ_j applied to w_i, and c_j = λ_j(q). Then

- (i) Σ_j a_ji = 0, Σ c_j = 1, |a_ji| <= c_j (because q ± w_i lies in T_ε);
- (ii) v_j = c' + Σ_i z_ji w_i with c' = lq+t and Σ_i |z_ji| <= l. With p_k = λ_k(c') this gives Σ_i z_ji a_ki = δ_jk − p_k;
- (iii) in Cartesian coordinates w_i = (X_i, ε a_2i, ε a_3i), X_i = a_3i + 2a_4i, so orthogonality reads X_i X_k + ε²(a_2i a_2k + a_3i a_3k) = 0 for i ≠ k.

**2. Compactness.** Suppose that for every ε in (0,1] some ratio l < 3+ε is possible. Then |a_ji| <= 1, 0 <= c_j <= 1, |z_ji| <= 4, and p_k = 1 − Σ_i z_ki a_ki is a polynomial in the rest. The conditions (i)-(iii) with l replaced by 3+ε are closed in (ε,a,z,c), so there is a solution at ε = 0, l = 3. At ε = 0, X_i X_k = 0 for i ≠ k, so at most one X_i is nonzero. Name the axes so that X_2 = X_3 = 0. It remains to show that this system has no solution.

**3. Equality.** Each c_j > 0: otherwise a_ji = 0 for all i, and δ_kj − p_j = 0 for all k, absurd. Next, 1−p_j = Σ_i z_ji a_ji <= 3c_j, and both sides sum to 3. Hence p_j = 1−3c_j, Σ_i|z_ji| = 3, and z_ji a_ji = |z_ji| c_j: if z_ji > 0 then a_ji = c_j, if z_ji < 0 then a_ji = −c_j. (*)

**4. The first axis.** The vertices have x = 0,0,1,2. Let r = X_1 and X = p_3+2p_4 = 3 − 3(c_3+2c_4). Combining the equations of (ii) for k = 3, 4 gives z_j1 r = x_j − X. As the x_j are not all equal, r ≠ 0; changing the sign of w_1 we may take r > 0. So by (*) a_j1 = c_j if x_j > X, and a_j1 = −c_j if x_j < X. For the axes i = 2,3 we have a_3i = −2a_4i.

*Touching at v4:* if |z_41| < 3 then z_4i ≠ 0 for some i in {2,3}, so |a_4i| = c_4 and 2c_4 = |a_3i| <= c_3.

**5. Cases.**

- X < 0: Σ_j a_j1 = Σ c_j = 1, not 0.
- X = 0: c_3+2c_4 = 1 = c_1+c_2+c_3+c_4, so c_4 = c_1+c_2; and a_31+a_41 = c_3+c_4 = −(a_11+a_21) <= c_1+c_2 = c_4, so c_3 <= 0. Contradiction.
- 0 < X < 1: c_1+c_2 = c_3+c_4 = 1/2, r = c_3+2c_4, X = 3−3r > 0, so z_41 r = 2−X = 3r−1 < 3r and v4 is touched: 2c_4 <= c_3. So c_4 <= 1/6 and r = 1/2+c_4 <= 2/3, giving X >= 1. Contradiction.
- X = 1: c_3+2c_4 = 2/3, z_31 = 0. Also a_11 = −c_1, a_21 = −c_2, a_41 = c_4, which gives a_31 = c_1+c_2−c_4 = 1−c_3−2c_4 = 1/3 and r = 1/3+2c_4 > 1/3, so z_41 = 1/r < 3 and 2c_4 <= c_3. As z_31 = 0, some z_3i ≠ 0 with i in {2,3}, so c_3 = |a_3i| = 2|a_4i| <= 2c_4. Hence c_4 = 1/6, c_3 = 1/3, r = 2/3, p_3 = 0, z_11 = z_21 = −3/2, so |z_12|+|z_13| = 3/2. The equation of (ii) for (j,k) = (1,3) becomes a_42 z_12 + a_43 z_13 = −1/4, with |a_42|, |a_43| <= 1/6. So equality holds termwise: for an i with z_1i ≠ 0, a_4i = −sgn(z_1i)/6, while a_1i = sgn(z_1i)c_1. From a_1i+a_2i = −a_3i−a_4i = a_4i we get |a_2i| = c_1+1/6 <= c_2. The same argument for v2 gives c_2+1/6 <= c_1. Contradiction.
- 1 < X < 2: c_4 = c_1+c_2+c_3 = 1/2, so X = −3c_3 < 0. Contradiction.
- X = 2: c_1+c_2+c_3 = a_41 <= c_4, so c_4 >= 1/2 and X <= −3c_3 < 0. Contradiction.
- X > 2: Σ_j a_j1 = −1, not 0.

So there is no solution, and the theorem follows. ∎

## Checks and remarks

- The infimum in the definition is over a nonempty set for every convex body (`classRatios_nonempty` in the Lean file), so the real `sInf` there is the true infimum.
- The Lean statement quantifies over all n >= 1 and all compact convex sets with nonempty interior. Homotheties are x -> l x + t; for l = 1 this also allows translations, which cannot change the infimum (D ⊂ C ⊂ D+t forces D = C by volume).
- `limit.py` minimises the ratio numerically in the limit system for vertices with x = 0, u, v, 1. Being a nonconvex local search, it gives upper estimates only. For (0,0,1/2,1), the case used here up to scaling, it found 3.263. On the tested grid (step 0.1) the value 3.000 appeared only for u = v and for (0,0,1,1).
- Not settled here: an explicit ε, the best constant in dimension 3, and dimensions n >= 4.

## Prior art and access

The project lookup (GitHub and local trackers) and several web searches found no earlier solution. Zenodo, the Palomar registry and Semantic Scholar could not be reached from this machine. Lassak's 2002 paper was not opened; Theorem 33 is quoted from the survey.

## References

- arXiv:2611.21947, Theorems 31-33, Problems 29 and 30.
- M. Lassak, Approximation of convex bodies by axially symmetric bodies, Proc. Amer. Math. Soc. 130 (2002), 3075-3084 (cited through the survey).
