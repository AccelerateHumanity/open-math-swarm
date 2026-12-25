# Centroid Banach-Mazur distance to the simplex: an instance above n (n = 3)

**Source.** "Banach-Mazur distance and related methods of comparing convex bodies", arXiv:2611.21947,
Problem 18, the "at the very least" part.

> Problem 18. For n = 3 (and other small values of n), determine max_{C in C^2} d^cen_BM(C,T) and
> max_{C,D in C^2} d^cen_BM(C,D). At the very least, find instances for which these quantities are
> strictly larger than n.

(`C^2` is a misprint for `C^n`.) Here T is a simplex and (Definition 6)
d^cen(C,D) = inf{ l : C ⊂ a(D) ⊂ h_l(C), cen C = cen a(D) = cen h_l(C) }, a affine, h_l a homothety of
ratio l > 0.

**Verdict.** The "at the very least" part is settled for n = 3. The two maxima are NOT determined here.

**Theorem 1.** Let M = { x in R^3 : x1^4 + 2 x2^4 + 3 x3^4 + 4 (x1+x2+x3)^4 <= 1 }. M is an
origin-symmetric convex body, and d^cen(M,T) > 3 for every tetrahedron T.

So M is an instance for the first quantity, and the pair (M,T) for the second. Theorem 1 is proved in
Lean (`solution.lean`, checker id own_arXiv_2611_21947_Problem_18_the_at_th_01f392a2). Theorem 2 below (every n >= 2) is proved on paper only.

## Proof of Theorem 1

**Step 1, coordinates.** Let M ⊂ S ⊂ h(M), where S = a(T) and all centroids agree. As M = -M,
cen M = 0, so h(x) = l x, and the vertices v0,...,v3 of S (whose centroid is their mean) have sum 0. Put
A1 = (v0+v1)/2, A2 = (v0+v2)/2, A3 = (v0+v3)/2. This is a basis, and v_i = s_i1 A1 + s_i2 A2 + s_i3 A3 with
s_0 = (1,1,1), s_1 = (1,-1,-1), s_2 = (-1,1,-1), s_3 = (-1,-1,1).
The barycentric coordinates of x = u1 A1 + u2 A2 + u3 A3 are (1 + s_i·u)/4. As M ⊂ S and M = -M,
|s_i·u| <= 1 whenever x is in M. Write F for the quartic form of M and G(u) = F(u1 A1 + u2 A2 + u3 A3).
By homogeneity

(1) (s_i·u)^4 <= G(u) for all u and i; and (2) G(s_i) = F(v_i) <= l^4, as v_i is in l M.

Since s_i·s_i = 3, (1) gives G(s_i) >= 81, so l >= 3.

**Step 2, G(s_i) = 81 for all i is impossible.** Suppose it holds. Then G(u) - (s_i·u)^4 >= 0 vanishes at
u = s_i, so its gradient vanishes there. Let X_k = (x_k,y_k,z_k), k = 1,2,3, be the k-th coordinates of
(A1,A2,A3), X_4 = X_1+X_2+X_3, and c = (1,2,3,4). Then G(u) = sum c_k (X_k·u)^4 and

sum_k c_k (X_k·s_i)^3 X_k = 27 s_i, i = 0,...,3.

Taking linear combinations over i (s_i1 s_i2 s_i3 = 1), all these moments vanish:

(3) sum c x y^3 = sum c x y^2 z = sum c x y z^2 = sum c x z^3 = 0, and sum c x^3 y = sum c x^3 z = 0.

(So G is even in u1.) X_1, X_2, X_3 are linearly independent, because G(u) = 0 forces u = 0 by (1). Put
v_k = (y_k,z_k) and [jk] = y_j z_k - z_j y_k. The first four equations say sum c_k x_k v_k⊗v_k⊗v_k = 0.
Contracting with the three other vectors gives

(4) x_k · prod_{j≠k} [kj] = 0 for k = 1,...,4.

Any three of X_1,...,X_4 are independent, with the single relation X_4 = X_1+X_2+X_3.

* *Two overlapping parallel pairs*, [jk] = [jl] = 0. Independence forces v_j = 0 and [kl] ≠ 0. For the
  other three rows k, l, m the relation then makes v_k, v_l, v_m pairwise non-parallel, so their cubes are
  independent and x_k = x_l = x_m = 0. The relation gives x_j = 0, so X_j = 0, a contradiction.
* *Two disjoint parallel pairs*, [jk] = [lm] = 0, the directions being different. The relation gives
  v_j = ±v_k. The independence of the cubes, and of the vectors themselves in the last two equations of
  (3), gives c_j x_j = ± c_k x_k and c_j x_j^3 = ± c_k x_k^3 with the same sign. Since c_j ≠ c_k this
  forces x_j = x_k = 0, and likewise x_l = x_m = 0, a contradiction.
* *At most one parallel pair* {j,k}. By (4) the other two rows have x_l = x_m = 0, so by the relation
  x_j = ± x_k ≠ 0. From (3), c_j v_j⊗3 = ∓ c_k v_k⊗3 and c_j v_j = ∓ c_k v_k. Comparing them gives
  (c_j^2 - c_k^2) v_k⊗3 = 0, so v_k = v_j = 0 and X_j, X_k are parallel, a contradiction.
  (With no parallel pair all x_k = 0, also a contradiction.)

In Lean this is the lemma `core`, with the cases written out for the weights 1, 2, 3, 4.

**Step 3, a uniform gap.** H = sum_i G(s_i) is a continuous function of the 3x3 matrix (A1,A2,A3). The
matrices satisfying (1) and H <= 1024 form a closed bounded set, on which H > 324 by Step 2. So
H >= 324 + d on it with a fixed d > 0, and by (2) l^4 >= 81 + d/4 for every admissible l.
Hence d^cen(M,T) >= (81 + d/4)^(1/4) > 3. QED

What the proof uses about the weights is that they are pairwise distinct. With weights (1,1,1,1) or
(1,1,2,2) the gradient equations do have real solutions (`gradient_check.py`).

## Theorem 2 (paper proof, not formalized)

**For every n >= 2 there is a symmetric convex body M in R^n with d^cen(M,T) > n; almost every small
perturbation of the ball in the family below works.**

Let V be the space of even polynomials of degree <= 2n+2 and N = dim V. For small p in V let
M_p = { |x| <= 2, q(x) <= 1 }, q = |x|^2 + p; this is a smooth symmetric convex body. Suppose
d^cen(M_p,T) = n. The infimum is attained by compactness, so M_p ⊂ S ⊂ n M_p for a simplex S with
vertices v_i of sum 0. Let b_i be the barycentric coordinates and g_i = (n+1) b_i - 1, which is linear.
Then g_i >= -1 on M_p, so |g_i| <= 1 there. The points w_i = v_i/n lie in M_p and g_i(w_i) = 1, so w_i is on
the boundary, g_i supports M_p at w_i, and

(5) q(w_i) = 1, grad q(w_i) = c_i g_i with c_i > 0, i = 0,...,n.

The g_i are determined by (w_i). The pairs (w,c) form a manifold of dimension n^2 + n + 1. For fixed (w,c),
(5) is a system of (n+1)^2 affine equations on p. They are independent: any two w_i, w_j are non-parallel
(n >= 2), so for each j ≠ i there is a linear form L_j with L_j(w_j) = 0 ≠ L_j(w_i); the polynomials
m·prod_{j≠i} L_j^2, with m even of degree <= 2, have zero 1-jet at every w_j, j ≠ i, and arbitrary 1-jet
at w_i. So the triples (w,c,p) satisfying (5) form a smooth manifold of dimension
n^2 + n + 1 + N - (n+1)^2 = N - n < N, and its projection to V is a null set. Any other small p gives
d^cen(M_p,T) > n. QED

## Remark on Problems 14 and 15 (paper proof, not formalized)

Let d^ctr(T,M) be the least l with M ⊂ S ⊂ l M, S an affine image of T and M centred at 0, without any
condition on the centroid of S. With b_i the barycentric coordinates of S and t_i = b_i(0), symmetry gives
|b_i - t_i| <= t_i on M, so 1 = b_i(v_i) <= (1+l) t_i, and summing over i gives l >= n, with equality only if
all t_i = 1/(n+1), that is, only if the centroid of S is 0. The infimum is attained, so d^ctr(T,M) = n would
give d^cen(M,T) = n. Hence Theorem 1 also gives d^ctr(T,M) > 3, which answers Problem 15 negatively, and
Theorem 2 gives a lower estimate above n in Problem 14 for every n >= 3.

## Numerics (not used in the proofs)

`numerics.py` minimizes the ratio over positions with a local search, so its values are only upper
estimates of the distances: 3.0142 for M, 3.071 for the weights (1,4,16,64), and 3.266 for the polytope
conv(±e1,±e2,±e3,±(2,2,2)). An earlier scouting note had 3.204 for that polytope, so the search used here
did not reach the minimum there. No numerical value is claimed as exact.

## What remains open or uncertain

* Both maxima in Problem 18 stay open.
* Prior art: no earlier solution was found by web searches and the local lookup. GitHub issue search was
  unavailable throughout (rate limit); Zenodo, the Palomar registry and Semantic Scholar were blocked. The
  search is therefore incomplete.

## References

* arXiv:2611.21947: Definition 6, Corollary 4, Problems 14-18, Theorem 28.
