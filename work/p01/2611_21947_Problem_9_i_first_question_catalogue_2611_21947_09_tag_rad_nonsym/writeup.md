# The Banach-Mazur radius of the class of n-dimensional convex bodies is smaller than n

**Source.** M. Lassak, S. J. Szarek, *Banach-Mazur distance and related methods of comparing convex
bodies*, arXiv:2611.21947, Problem 9 (i), first question: "Is the radius of C_n strictly smaller
than n for n >= 3?" (the second question, "Is it << n?", is **not** addressed here).

**Verdict.** Yes. Complete proof below; statement and proof are formalised in `solution.lean`
(checker: PASS, id `own_arXiv_2611_21947_Problem_9_i_first_q_a499414b`, standard axioms only).

**Definitions.** A convex body is a compact convex set with nonempty interior in R^n.
d(C,D) = inf{ r : D ⊂ a(C) ⊂ h_r(D) } over affine bijections a and homotheties h_r of ratio r > 0.
rad = inf_K sup_L d(K,L). In Lean the values lie in [0,∞], so no junk values occur; the paper does not
write a formula for "radius" but uses it in this sense. The centre K found below satisfies
sup_L d(K,L) < n, so it does not matter whether one writes inf or min.

**Theorem.** For every n >= 3 there are a convex body K and r < n with d(K,L) <= r for all convex
bodies L. One can take K = K_e = conv(B ∪ {(1+e)v_0,...,(1+e)v_n}) for some small e > 0, where B is the
unit ball and v_0,...,v_n are the vertices of a regular simplex inscribed in B.

The proof is non-quantitative (two compactness arguments): it gives no explicit e or r.
It follows the scout's plan (perturb the ball towards the simplex), but does not quote the theorem of
Leichtweiss and Palmon (d(L,B) = n only for simplices); step 3 with K = B contains a proof of it for n >= 3.

## Proof

Notation: <.,.> inner product, h_C(x) = max_{p in C} <x,p>. A regular simplex inscribed in B is
v_0..v_n with |v_i| = 1, <v_i,v_j> = -1/n (i ≠ j). Such vectors sum to 0, and n of them form a basis.

**1. Maximal position.** Every body has an affine image C ⊂ B such that no affine image of C inside B
has larger volume (compactness). Then John's decomposition holds: there are finitely many
u_i in C ∩ S^{n-1} and w_i >= 0, sum w_i = 1, sum w_i u_i = 0, sum w_i <x,u_i>^2 = |x|^2/n for all x.
(Otherwise separate (I/n, 0) from the compact convex hull of the points (u u^T, u), u in C ∩ S^{n-1}. This gives A, b with
tr A > 0 and <Au+b,u> < 0 for all contact points u; for small t > 0 the map p -> p + t(Ap+b) keeps C in B
and has determinant > 1, a contradiction.)

**2. Bad points.** Let |x| = 1 and c = h_C(x). Summing w_i (c - <x,u_i>)(<x,u_i> + 1) >= 0 gives c >= 1/n;
hence B/n ⊂ C. Call a unit vector v *bad* if h_C(-v) = 1/n, i.e. <v,p> >= -1/n on C. For bad v the sum of the
nonnegative terms w_i(<v,u_i> + 1/n)(1 - <v,u_i>) is 0, so each u_i with w_i > 0 is v or satisfies
<v,u_i> = -1/n; as sum w_i <v,u_i> = 0, some such u_i equals v. So v is in C, and applying the
same to another bad v' at this u_i gives <v',v> = -1/n. For k distinct bad points with sum s,
|s|^2 = k(n+1-k)/n and <s,v> = (n+1-k)/n for each of them; so k <= n+1.

* If k = n+1, the bad points form a regular simplex, and C is its convex hull, because
  p = sum_i (1 + n<v_i,p>)/(n+1) v_i for all p.
* If k <= n, there is a unit vector e with

      (*)   1/3 + <e,v>^2 < -n<e,v>   for every bad v.

  For k = 0 any e works. For 1 <= k <= n take e = -s/|s|. Then <e,v> = -q with q > 0 and
  q^2 = (n+1-k)/(nk), which lies in [1/n^2, 1]. So nq >= 1 and q^2 <= q <= nq/3, whence
  nq - q^2 >= (2/3)nq > 1/3.

**3. Perturbation lemma.** Let C be in maximal position, let e satisfy (*), let K ⊃ B be a set and m > 0 such that
for each unit x either h_K(x) <= 1 or h_K(x) <= n h_C(x) - m. Then d(K,C) < n.

*Proof.* Put Ap = -(<e,p>e + p/3) and C_t = {p + t(Ap+e) : p in C}. For |u| = 1,
<Au+e,u> = -<e,u>^2 + <e,u> - 1/3 < 0, so C_t ⊂ B ⊂ K for small t > 0, as in step 1. We show K ⊂ (n - c)C_t
for some c > 0. Let f(x) = n h_C(x) - 1 >= 0 and g(x) = n<e,x> - <e,x>^2 - 1/3 on the sphere. If f(x) = 0,
then -x is bad and g(x) > 0 by (*). By compactness there is y > 0 with f(x) >= y or g(x) >= y for each unit x.
Since |Ap+e| <= 3 on B, h_{C_t} >= h_C - 3t.
 - If h_K(x) <= 1 and f(x) >= y: n h_{C_t}(x) >= 1 + y - 3nt.
 - If h_K(x) <= 1 and g(x) >= y: use the point x/n of C; n<x, x/n + t(Ax/n + e)> = 1 + t g(x) >= 1 + ty.
 - Otherwise n h_{C_t}(x) >= h_K(x) + m - 3nt.

So for t small there is c > 0 with n h_{C_t}(x) >= h_K(x) + c for all unit x. As h_{C_t} <= 1,
(n - c)h_{C_t} >= h_K, that is K ⊂ (n-c)C_t ⊂ (n-c)K. ∎

With K = B: if C is not a simplex, d(B,C) < n.

**4. Bodies near the simplex.** Let 0 < e <= 1/2 (from here on e is the parameter of K_e).
K_e and the body K'_e built from another inscribed regular simplex are isometric. Let C be in maximal position.
 - If C is a simplex, its vertices w_i are a regular simplex and, for K'_e built on it,
   (1+e)C ⊂ K'_e ⊂ nC, so d(K_e,C) <= n/(1+e) < n.
 - If C is not a simplex, but some inscribed regular simplex (p_i) has each p_i within 1/6 of C, use step 3 with
   K'_e = conv(B ∪ {(1+e)p_i}), m = 1/2. Indeed let T = max_i <x,p_i>. If (1+e)T <= 1, then h_K(x) <= 1.
   Otherwise T >= 2/3 and n h_C(x) - 1/2 >= 3(T - 1/6) - 1/2 = 3T - 1 >= max(1, 3T/2) >= h_K(x). So d(K_e,C) < n.

**5. A squeezed simplex is regular.** Let C be a simplex with vertices p_i, B/n ⊂ C ⊂ B, and barycentric coordinates f_i.
Since -p_i/n is in C, 0 <= f_i(-p_i/n) and 0 = (p_i + n(-p_i/n))/(n+1) give f_i(0) >= 1/(n+1); the sum over i is 1, so
f_i(0) = 1/(n+1). The linear part l_i satisfies l_i >= -1/(n+1) on B/n, so its norm is <= n/(n+1), and
l_i(p_i) = n/(n+1) with |p_i| <= 1. Hence l_i(x) = n/(n+1) <p_i,x>, |p_i| = 1, and f_i(p_j) = 0 gives <p_i,p_j> = -1/n.

**6. One e for all bodies.** Let X be the set of convex C with B/n ⊂ C ⊂ B, compact in the Hausdorff metric
(Blaschke). If C, C' in X have Hausdorff distance < t, then C ⊂ (1+nt)C' and C' ⊂ (1+nt)C, so d(C,C') <= (1+nt)^2.
*Claim:* for all small e > 0, d(K_e,L) < n for every L in maximal position (such L are in X). By compactness of X it is
enough to prove this for e near 0 and L near a fixed C in X.
 - If C is not a simplex, d(B,C) < n by step 3 (applied to the maximal position of C), and
   d(K_e,L) <= d(K_e,B) d(B,C) d(C,L) <= (1+e) d(B,C) (1+nt)^2 < n for e and t small.
 - If C is a simplex, it is regular and inscribed by step 5; every L within 1/6 of C is covered by step 4.

**7. Uniform bound.** Fix such an e and K = K_e. Every C in X is an affine image of a body in maximal position, so
d(K,C) < n, and d(K,L) <= d(K,C)(1+nt)^2 stays below a constant < n for L near C. By compactness of X there is r < n with d(K,L) <= r on X.
Every convex body has an affine image in X (its maximal position), and d is affinely invariant. So rad <= r < n. ∎

## Verification

* `solution.lean` contains definitions, statement and the entire argument (including John's decomposition,
  steps 1-7), with no result of the literature assumed. Axioms: propext, Classical.choice, Quot.sound.
* No numerical experiments were made; the check is the formal proof.

## What remains open

* The second question of Problem 9 (i) (is the radius << n?) and Problem 9 (ii).
* No explicit upper bound for the radius is obtained.

## Prior art

The project's lookup (GitHub, list of recent arXiv papers) and several web searches gave no solution of this question.
Zenodo, the Palomar registry and Semantic Scholar could not be opened, so novelty is not certain.
For n = 2 the radius is at most 117/70 (Brodiuk, Palko, Prymak), as quoted in the source.

## References

* M. Lassak, S. J. Szarek, arXiv:2611.21947 (read: definitions, Sections 2-4 in part).
* K. Leichtweiss, Über die affine Exzentrizität konvexer Körper, Arch. Math. 10 (cited in the source; not read).
* O. Palmon, The only convex body with extremal distance from the ball is the simplex, Israel J. Math. 80 (1992) (not read).
* S. Brodiuk, N. Palko, A. Prymak, On Banach-Mazur distance between planar convex bodies, arXiv:1707.04830 (search extract only).
