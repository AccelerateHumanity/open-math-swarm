# A restricted Besicovitch-Federer theorem for the light-cone curve

**Source.** D. Dąbrowski, *Survey on Favard length and rectifiability*, arXiv:2610.35502, Problem 5.6.

**Verdict.** The answer is yes. The complete argument is below and is formalized in `solution.lean`, which the checker accepted.

## Statement

Let gamma(t) = (cos 2 pi t, sin 2 pi t, 1)/sqrt 2 and rho_t(x) = x . gamma(t) for x in R^3.

**Theorem.** Let E in R^3 be compact and purely 1-unrectifiable with H^1(E) < infinity. Then H^1(rho_t(E)) = 0 for a.e. t.

Pure unrectifiability is used only for Lipschitz graphs over lines (Definition 2.2 of the survey, transferred to R^3). Testing on all rectifiable curves is a formally stronger hypothesis, so that version follows too (`solution_curves` in the Lean file).

## Idea

The usual proof studies cones around the plane gamma(t)^perp. For an arc J of length d of the curve, the directions killed by some t in J contain a cone around a plane, but its aperture is only about d^2, because directions near the light cone are tangent. Density points of the good parameters do not give an error o(d^2).

The remedy is to measure points with a norm adapted to J (a Lorentz-type rescaling), in which the aperture is of order 1 and all constants are independent of J. That norm is at most the Euclidean norm. This is the direction needed, because the final density argument only covers by sets of small Euclidean diameter.

## Notation

Write mu = H^1 restricted to E. For J = [q, q+d] with 0 < d <= 1/7 put

- N(x) = max of |rho_t(x)| over the three points t = q, q+d/2, q+d,
- l(x) = the sum of rho_t(x) over the same three points.

**(1)** N(x) <= |x| and |l(x)| <= 3N(x). N is a norm, so |x| <= C_J N(x) for some C_J.

**(2)** If |l(x)| < N(x), then rho_t(x) = 0 for some t in J.
Otherwise t -> rho_t(x) has constant sign on J, so |l(x)| is the sum of the three absolute values, which is at least N(x).

**(3)** For s, t in J: |rho_s(x) - rho_t(x)| <= 20 (|s-t|/d) N(x).
Proof. Put c = q+d/2 and u = pi d <= 1/2. Write rho_{c+v}(x) = A + P sin(2 pi v) + Q cos(2 pi v). The three values at v = -d/2, 0, d/2 give |P| sin u <= N and |Q|(1 - cos u) <= 2N. Since sin u >= u/2 and 1 - cos u >= u^2/4, we get |P| <= 2N/u and |Q| <= 8N/u^2. For |a|, |b| <= u we have |sin a - sin b| <= |a-b| and |cos a - cos b| <= u|a-b|. So the difference is at most (|P| + |Q|u) 2 pi |s-t| <= (10N/u) 2 pi |s-t| = 20 (|s-t|/d) N. The bounds on P, Q and |A| <= N + |Q| also give the constant C_J in (1). QED

## Step 1: good pairs

For an integer n >= 0, call (a,t) with a in E *n-good* if

- (i) mu{x : |rho_t(x-a)| <= s} <= n s for all s > 0, and
- (ii) x in E, |x-a| <= 1/(n+1) and rho_t(x-a) = 0 imply x = a.

**Lemma 1.** If for some t the set {a : (a,t) is n-good} is mu-null for every n, then H^1(rho_t(E)) = 0.

Proof. For a.e. y the fibre E ∩ rho_t^{-1}(y) is finite. To see this, cover E for each m by sets T_i^m of diameter at most 1/(m+1) with sum of diameters at most H^1(E)+1, and let g_m(y) be the number of i with y in the closure of rho_t(T_i^m). Then the integral of g_m is at most H^1(E)+1, so liminf g_m is finite a.e. by Fatou. If the fibre over y has at least k points, then g_m(y) >= k for large m.
Also, for a.e. y the finite measure (rho_t)_# mu has finite derivative at y, hence (rho_t)_# mu([y-s,y+s]) <= Ms for all s > 0 with some M. For such y every a in E over y is n-good for all large n. So rho_t(E) is covered by a null set and the images of the sets of n-good points, which are H^1-null because rho_t is 1-Lipschitz. QED

The set G_n of n-good pairs is Borel. Condition (i) is closed in (a,t), since E is compact. The failure of (ii) is the union over m of the closed sets where some x in E has 1/(m+1) <= |x-a| <= 1/(n+1) and rho_t(x-a) = 0.

By Lemma 1 and Fubini it is enough to show, for each n, that for mu-a.e. a the slice G^a = {t : (a,t) in G_n} is Lebesgue null.

## Step 2: a fixed arc

Fix n and put eta = 1/(200000(n+1)). If |G^a| > 0, a density point of G^a gives a rational q and an integer k >= 0 such that J = [q, q+d], d = 1/(k+7), satisfies |J \ G^a| < eta d. There are countably many pairs (q,k), so it is enough to show H^1(A) = 0 for each fixed J, where

A = {a in E : |J \ G^a| < eta d}.

The number eta depends only on n and was fixed before J.

**Lemma 2.** If a is in A and 0 < r <= r_1 := 1/((n+1) C_J), then
mu{x : N(x-a) <= r, |l(x-a)| < N(x-a)} <= 140 n eta r.

Proof. Choose a compact K in J ∩ G^a with |J \ K| < eta d. It is nonempty as eta < 1. For t in J \ K let D(t) = dist(t,K), so 0 < D(t) <= d. By Vitali, choose a countable set U in J \ K for which the balls B(b, D(b)/2), b in U, are disjoint and every B(t, D(t)/2) lies in some B(b, 5D(b)/2). Each B(b, D(b)/2) ∩ J misses K and has length at least D(b)/2, so the sum over U of D(b)/2 is at most eta d.

Let x in E be in the set of the lemma. By (2), rho_t(x-a) = 0 for some t in J. Here x is not a, and |x-a| <= C_J r <= 1/(n+1), so t is not in G^a by (ii), and t is in J \ K. Take b in U with |t-b| <= 5D(b)/2, and p_b in K with |b-p_b| = D(b). Then |t-p_b| <= 7D(b)/2, and (3) gives |rho_{p_b}(x-a)| <= 70 D(b) r/d. By (i) at p_b, the mass of these x is at most 70 n D(b) r/d. Summing over U gives at most (140 n r/d)(eta d) = 140 n eta r. QED

**Lemma 3.** If F is in E and N(x-y) <= 3|l(x-y)| for all x, y in F, then H^1(F) = 0.

Proof. l(x) = x . w with w the sum of the three vectors gamma, and w is not 0 since its third coordinate is positive. With v = w/|w| we get |x-y| <= 3 C_J |w| |(x-y) . v| on F. So F is the image of a subset of R under a Lipschitz map g with g(t) . v = t. Extend g to a Lipschitz map on R and replace it by g(t) + (t - g(t) . v)v. Its range is a Lipschitz graph containing F, and E is purely unrectifiable. QED

## Step 3: the cone lemma

**Lemma 4.** Let lambda = 140 n eta. For every z and every r > 0 with 4r <= r_1,
mu(A ∩ {N(x-z) <= r}) <= 700 lambda r.

Proof. Let A_0 = A ∩ {N(x-z) <= r}, and let F be the set of a in A_0 with N(x-a) <= 3|l(x-a)| for all x in A_0. By Lemma 3, mu(F) = 0. For a in A_0 \ F let H = H(a) be the supremum of N(x-a) over x in A_0 with 3|l(x-a)| < N(x-a). Then 0 < H <= 2r. Choose such a point b with N(b-a) >= 3H/4.

*Strip estimate.* Let x be in A_0 with |l(x-a)| <= H/12.
If 3|l(x-a)| < N(x-a), then N(x-a) <= H and |l(x-a)| < N(x-a).
Otherwise N(x-a) <= H/4. Then N(x-b) >= H/2 and N(x-b) <= 5H/4, while |l(x-b)| <= H/12 + N(b-a)/3 <= 5H/12 < N(x-b).
So the strip lies in the union of the Lemma 2 sets for (a, H) and (b, 2H). Both radii are at most 4r <= r_1, and the strip has mass at most 3 lambda H.

*Covering.* Apply Vitali on R to the intervals with centre l(a) and radius H(a)/60. This gives a countable disjoint subfamily whose 5-fold enlargements, of radius H/12, cover l(A_0 \ F). So the corresponding strips cover A_0 \ F. The disjoint intervals have length H/30 and lie in the interval with centre l(z) and radius 3r + r/30 <= 7r/2, so the sum of H/30 is at most 7r. The total mass is at most 3 lambda . 30 . 7r = 630 lambda r. QED

## Step 4: conclusion

Since 700 . 140 n eta < 1/2, Lemma 4 gives mu(A ∩ {N(x-a) <= r}) <= r/2 for all a in A and 0 < r <= r_1/4. Letting r decrease, the bound also holds for r = 0.

Cover A by sets T_i of Euclidean diameter d_i < r_1/4. If T_i meets A at a_i, then A ∩ T_i is in {N(x-a_i) <= d_i}, because N <= |.|. So H^1(A ∩ T_i) <= d_i/2, and H^1(A) is at most half the sum of the d_i. Taking the infimum over covers and letting the diameters tend to 0 gives H^1(A) <= H^1(A)/2. As H^1(A) is finite, H^1(A) = 0. This proves the theorem. QED

## Why this does not contradict the great-circle example

For gamma(t) = (cos, sin, 0) the function N is not a norm on R^3: it vanishes on the vertical axis. The inequality |x| <= C_J N(x), used in Lemmas 2 and 3, then fails.

The proof uses only that the three-point norm on short arcs satisfies (1)-(3) with constants in (2) and (3) that do not depend on the arc. This should hold for other smooth curves with gamma, gamma', gamma'' linearly independent. That extension was not written out or checked and is not claimed.

## Verification

- `solution.lean` was accepted by the project checker, id `own_arXiv_2610_35502_Problem_5_6_a3dd4863`, with only the axioms propext, Classical.choice and Quot.sound. It proves `Statement` for Lipschitz graphs, and `solution_curves` for all Lipschitz images of the line.
- No numerical experiment was run. The search for a counterexample planned for this route was dropped once the analysis of near-lightlike secants led to a proof.

## Relation to the parallel routes

The routeC folder holds an independently written Lean proof of the same theorem, accepted 20 seconds before this one (id `own_arXiv_2610_35502_Problem_5_6_4be0c9c1`). RouteB has an independent paper proof. Both were opened only after this proof had been accepted. All three rest on the same idea (rescaling adapted to a short arc). By the project's rule this entry is recorded as a duplicate.

## Uncertainty about priority

Several web searches and the project lookup found no earlier solution. Semantic Scholar, Zenodo and the Palomar registry could not be reached, and most GitHub issue queries hit a rate limit, so priority is not certain. In arXiv:2511.12636 only the abstract, the opening of the introduction and the theorem list were read. Its main theorem concerns sets of planes of positive Grassmannian measure, which does not cover a one-parameter family of lines in R^3.

## References

- D. Dąbrowski, Survey on Favard length and rectifiability, arXiv:2610.35502 (Problem 5.6, Definition 2.2 and the text around them were read).
- E. Tasso, Besicovitch-Federer projection theorem for measures, arXiv:2511.12636 (partly read, see above).
- P. Mattila, Geometry of Sets and Measures in Euclidean Spaces, 1995, Chapters 15 and 18 (the classical scheme, cited from memory).
