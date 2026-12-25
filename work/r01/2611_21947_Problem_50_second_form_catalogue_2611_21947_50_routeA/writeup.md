# Linear stability of the maximal Banach-Mazur distance to the ball in dimension 3

**Source.** "Banach-Mazur distance and related methods of comparing convex bodies", arXiv:2611.21947, Problem 50.
The same question is raised by Grundbacher and Kobos, arXiv:2407.08829, end of Section 3.

**Question.** If K is a centrally symmetric convex body in R^3 and d(K,B) >= sqrt3 - eps, does it follow that
min{d(K,B_1^3), d(K,B_inf^3)} - 1 = O(eps), or at least O(eps^alpha) for some universal alpha in (0,1)?
Here d(C,D) = inf{l : D ⊂ a(C) ⊂ h_l(D)}, over affine maps a and homotheties h_l of ratio l > 0 (Definition 1).

**Verdict: yes, with the linear rate O(eps).**

**Theorem.** There is a constant C such that for every eps > 0 and every centrally symmetric convex body K in R^3,
d(K,B) >= sqrt3 - eps implies min{d(K,B_1^3), d(K,B_inf^3)} - 1 <= C eps.

The full proof, including the theorem itself with no cited input beyond Mathlib, is checked in Lean: `solution.lean`,
id `own_arXiv_2611_21947_Problem_50_cf00ae0b` (axioms: propext, Classical.choice, Quot.sound).

## Proof

Write r = d(K,B). Translate K to be symmetric about 0.

**1. Certificate (Ader).** The infimum over linear positions is attained (compactness), so we may assume
B ⊂ K ⊂ rB with r minimal over linear images. Let X = {x in K : |x| = r} and
U = {u : |u| = 1, <k,u> <= 1 for all k in K}. Then conv{xx^T/r^2 : x in X} and conv{uu^T : u in U} meet.
Otherwise a linear functional on matrices separates them. After symmetrizing it and subtracting a multiple of the trace,
it is a symmetric F with <x,Fx> < 0 on X and <u,Fu> > 0 on U. For small t > 0 the map S = I + tF gives
|Sx| <= rho < r on K, and |S^{-1}u| <= 1 for all u in the polar of K, that is, B ⊂ S(K) ⊂ rho B.
This contradicts minimality. By Caratheodory (space of dimension 9) there are weights lam_i, mu_j >= 0, each family with
sum 1, and u_i in U, x_j in X (i, j = 1..10) with

  sum_j mu_j x_j x_j^T = r^2 N,  N := sum_i lam_i u_i u_i^T,  tr N = 1.   (*)

By symmetry of K, |<x_j,u_i>| <= 1.

**2. Energy.** From (*), sum_{i,j} lam_i mu_j <x_j,u_i>^2 = r^2 tr(N^2) >= r^2/3. The left side is at most 1. Hence r^2 <= 3 and

  lam_i mu_j (1 - <x_j,u_i>^2) <= 1 - r^2/3  for every pair i, j.   (**)

If r >= sqrt3 - eps, the right side is at most 2 eps.

**3. Exact case r^2 = 3.** Equality forces N = I/3, so sum lam_i u_i u_i^T = I/3 and sum mu_j x_j x_j^T = I, and
<x_j,u_i> = ±1 whenever lam_i, mu_j > 0. Call such points heavy.

*Dichotomy.* Take three linearly independent heavy u's. Either
(a) every sign pattern in {±1}^3, up to a global sign, is taken by some heavy x on them, or
(b) there are three pairwise orthogonal heavy x's.
Suppose the pattern p is missing, and put v_k = p_k u_k. Then (<x,v_k>)_k is never (1,1,1) or (-1,-1,-1) for heavy x, so
exactly one coordinate differs in sign from the other two. Let z_1 = v_2+v_3, z_2 = v_1+v_3, z_3 = v_1+v_2.
For every heavy x exactly one <x,z_k> is nonzero, so <z_k,z_l> = sum_j mu_j <x_j,z_k><x_j,z_l> = 0 for k ≠ l.
Thus the z_k form an orthogonal basis and each heavy x is a multiple of one z_k. Each z_k is used, since otherwise
|z_k|^2 = sum mu_j <x_j,z_k>^2 = 0. This gives (b).

The dichotomy also holds with the roles of u and x exchanged. If (b) held both ways there would be an orthonormal basis of
heavy u_1,u_2,u_3 and orthogonal heavy x, x', so 0 = <x,x'> = sum_k <x,u_k><x',u_k>, a sum of three signs, which is
impossible. So either
(A) three heavy u's see all sign patterns among heavy x's, or
(B) three heavy x's see all sign patterns among heavy u's.

**4. Compactness.** There is c > 0 such that every certificate with r >= sqrt3 - c satisfies (A) or (B) with all weights
used larger than c and all sign conditions strict. Otherwise take certificates violating this with c = 1/(n+1). They lie in a
compact set, and a subsequence converges to a certificate with r = sqrt3. That one satisfies (A) or (B) by step 3, and these
are finitely many strict inequalities, so they persist along the subsequence: a contradiction.

**5. Linear rate.** Let eps < min(c, c^2/4) and eta = 2 eps/c^2 < 1/2. For a heavy pair with sign s, (**) gives
c^2 (1 - <x,u>^2) <= 2 eps, hence 1 - eta <= s<x,u> <= 1.

*Case (A).* Let Tx = (<x,u_k>)_k. Then T(K) ⊂ cube. For any functional a, choose the pattern sign(a): some x in K has
<a,Tx> >= (1-eta) sum|a_k|, so by separation (1-eta) cube ⊂ T(K). Hence d(K, cube) <= 1/(1-eta).

*Case (B).* Let Ta = sum a_k x_k. Then T(octahedron) ⊂ K. For any a, choosing the pattern sign(a) gives u in the polar of K with
<Ta,u> >= (1-eta) sum|a_k|. So T is injective, and Ta in K implies sum|a_k| <= 1/(1-eta). Hence
d(K, octahedron) <= 1/(1-eta).

In both cases the minimum is at most 1/(1-eta) <= 1 + 2 eta = 1 + (4/c^2) eps.

**6. Large eps.** For eps >= e0 = min(c, c^2/4), octahedron ⊂ B ⊂ K ⊂ sqrt3 B ⊂ 3 octahedron gives
d(K, octahedron) - 1 <= 2 <= (2/e0) eps. So C = 4/c^2 + 2/e0 works. QED

## Remarks

- Step 3 also gives the equality case (only parallelepipeds and octahedra), so the characterization by
  Grundbacher and Kobos is not used as input.
- The constant c comes from compactness, so C is not explicit.
- The linear rate gives the weaker O(eps^alpha) form for every alpha in (0,1) as eps -> 0.
- The assigned route was a search for a counterexample. None was run, because the proof above was found first.

## Lean statement

`Swarm.Statement` quantifies over all convex bodies symmetric about an arbitrary center. It uses the affine Definition 1 literally
(invertible affine map, homothety with arbitrary center and positive ratio), and asserts one constant for all eps > 0.

## Prior art and limits of the search

arXiv:2407.08829 has the n=3 equality case and stability only for n=2; it names Ader decompositions as a possible way forward for n=3.
Web searches (extracts only) and the tracker lookup found no solution for n=3. Zenodo, the Palomar registry and Semantic Scholar
could not be reached, and part of the GitHub search failed on rate limits, so priority is not certain.

## References

1. arXiv:2611.21947, Problem 50 and Definition 1 (relevant passages read).
2. F. Grundbacher, T. Kobos, On Certain Extremal Banach-Mazur Distances and Ader's Characterization of Distance Ellipsoids, arXiv:2407.08829 (relevant passages read).
3. arXiv:2607.27041, on stability near the simplex (text searched only).
