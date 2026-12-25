# Every three-dimensional convex body is at Banach-Mazur distance at most 21/5 from the tetrahedron

**Source.** M. Lassak, S. J. Szarek, *Banach-Mazur distance and related methods of comparing convex bodies*,
arXiv:2611.21947, Problem 12 (Section 4). Novotny proved d(C,T) <= 13/3 for every C in C^3 and the tetrahedron T;
"Improve this estimate or show that it is optimal. More generally, improve the estimate (24) for bodies C in C^n for
general n", where (24) is d(C,T) <= n + 2.

**Definition** (Definition 1 of the source). d(C,D) = inf{ l : D ⊂ a(C) ⊂ h_l(D) }, a affine, h_l a homothety of
ratio l > 0.

**Verdict: partial.** The first request is answered: 13/3 is not optimal.

> **Theorem.** For every convex body C in R^n, n >= 2, and the n-simplex T: d(C,T) <= n(2n+1)/(n+2).
> In particular d(C,T) <= 21/5 = 4.2 < 13/3 = 4.333... for n = 3.

The best constant for n = 3 stays open, and so does an explicit improvement for general n. The formula gives 5/2 for
n = 2 (known; 9/4 is known too), 6 = n + 2 for n = 4, and is worse than n + 2 for n >= 5. **So only n = 3 is new.**

The case n = 3 is formalised in `solution.lean`: checker PASS, id `own_arXiv_2611_21947_Problem_12_n_3_0128bab7`,
axioms propext, Classical.choice, Quot.sound. (Lemma `bound` in that file is the theorem for all n >= 2.)

## Proof

Let conv(p_0,...,p_n) be a simplex of maximal volume with vertices in C, and L_0,...,L_n its barycentric coordinates,
so sum_j L_j(x) = 1 and sum_j L_j(x) p_j = x. Replacing p_j by x in C multiplies the volume by |L_j(x)|, hence
|L_j| <= 1 on C. Let m_j = max_C(-L_j), attained at y_j in C. Then 0 <= m_j <= 1. Put S = sum_j m_j <= n + 1.

**Bound 1 (known): d(C,T) <= 1 + S.** For x in C,
x = -sum m_j p_j + (1+S) sum_j ((L_j(x)+m_j)/(1+S)) p_j, and the last sum is a point of the simplex.

**Bound 2: d(C,T) <= n^2 - nS/2.** Let r = 1/(n - S/2). Since S <= n+1 and n >= 2, 0 < r <= 2. Put

  g = sum_j r(1 - m_j/2) p_j,  u_k = g - r p_k  (k = 0,...,n).

*(a) u_k is in C.* Expanding y_k = sum_j L_j(y_k) p_j,

  u_k = (r/2) y_k + sum_j x_j p_j,  x_j = r(1 - m_j/2) - r[j=k] - (r/2) L_j(y_k).

For j = k: L_k(y_k) = -m_k gives x_k = 0. For j ≠ k: x_j >= r(1 - 1/2 - 1/2) = 0, because m_j <= 1 and L_j(y_k) <= 1.
The coefficients add up to r/2 + r(n+1) - rS/2 - r - r/2 = r(n - S/2) = 1. So u_k is a convex combination of points
of C.

*(b) C is in a homothetic copy of U = conv(u_0,...,u_n) of ratio n/r.* Let x be in C and b_k = (1 - L_k(x))/n. Then
b_k >= 0 and sum b_k = 1. The point z = sum b_k u_k of U equals g - (r/n)(sum_k p_k - x), so
x = (sum_k p_k - (n/r) g) + (n/r) z.

U is an n-simplex (a homothetic copy of the simplex of the p_k with ratio -r), U ⊂ C ⊂ t + (n/r)U, and
n/r = n^2 - nS/2.

**Conclusion.** The first bound increases with S, the second decreases, and they agree at S = 2(n^2-1)/(n+2), where
both equal n(2n+1)/(n+2). So the smaller one is at most n(2n+1)/(n+2) for every S. (For n = 3: S = 16/5.)
All simplices are affinely equivalent and d is affinely invariant. ∎

## Limits of the method, and computations

`check.py` (runs in seconds) tests (a) on random data for n = 2, 3, 4 and checks the example below.
`search.py` maximises min(1+S, n/r*) numerically, r* being the largest copy of -T in conv(p's and y's).

* *n = 3, only |L_j| <= 1 used:* the search reaches 4.19999, so 21/5 looks like the limit of the argument as it stands.
* *n = 3, using also that no simplex spanned by the p's and y's is larger than T:* the largest value found was about
  3.89. This is heuristic (few random starts), not a bound; it suggests that a computer-assisted proof could reach
  about 4.
* *n = 4: the method gives nothing below 6, even with all volume conditions.* Take five points with barycentric
  coordinates L_i(y_i) = -1, L_{i±1}(y_i) = 1, L_{i±2}(y_i) = 0 (indices mod 5). An exact integer computation
  shows that all 252 determinants of 5 of the 10 points p_i, y_i lie in {-1,0,1}, so T has maximal volume in the hull
  of the 10 points. Here S = 5, and the linear program gives r* = 2/3: both bounds are 6 for this T. This is not a body
  far from the simplex: the maximal simplex p_0,p_1,p_2,y_0,y_3 gives distance at most 3. For n >= 4 the simplex of
  maximal volume therefore has to be chosen, not taken arbitrarily.

The searches above run over the data (p,y) of the proof. No separate search for bodies far from the simplex was made
here, and no lower bound is claimed.

## What remains uncertain

* Priority. Novotny's paper (Geom. Dedicata 50 (1994)) and the papers of Lassak and Guo were not opened. The
  survey, posted in November 2026, cites 13/3 for n = 3 and asks for an improvement. Web searches showed none; the GitHub
  lookup showed none either, but part of it failed on the API rate limit. Zenodo, the Palomar registry and Semantic Scholar could not be reached.
* The true maximum for n = 3.

## References

1. M. Lassak, S. J. Szarek, arXiv:2611.21947 (introduction and Section 4 read in part).
2. P. Novotny, Approximation of convex bodies by simplices, Geom. Dedicata 50 (1994), pages 35-55 according to the survey, 53-55 according to a
   search extract (not opened).
3. M. Lassak, Approximation of convex bodies by inscribed simplices of maximum volume, Beitr. Algebra Geom. 52 (2011) (not opened).
4. R. Fleischer, K. Mehlhorn, G. Rote, E. Welzl, C. Yap: 9/4 for n = 2 (as cited in the survey, not opened).
5. The general Lean lemmas on simplices and distances come from this project's earlier accepted file on the same problem (branch cloud/p01).
