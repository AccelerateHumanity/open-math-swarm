# Convex bodies at Banach-Mazur distance greater than n from the simplex, in every dimension n >= 2

**Source.** Problem 8(i) of *Banach-Mazur distance and related methods of comparing convex bodies*, arXiv:2611.21947.

**Statement.** For convex bodies C, D in R^n let d(C,D) = inf{ r : D ⊂ a(C) ⊂ h_r(D) }, over affine bijections a and homotheties h_r of positive ratio r. Problem 8(i) asks: for n >= 3, do there exist convex bodies K_n, L_n in R^n with d(K_n,L_n) > n?

**Theorem.** Yes. For every n >= 2 there is a convex body C in R^n with d(C,T) > n, T the n-simplex.

**Verdict.** Claimed proof, for all n. It is an existence proof (Sard's theorem and a dimension count): it gives no explicit body, and the excess over n is not estimated. Problem 8(ii) is not touched. The proof has not been refereed and is not formalised (see the end).

**Idea.** For a centrally symmetric body M, d(M,T) = n. Move M by a small odd perturbation of size ε. To first order the distance cannot go up, because the optimal simplices come in pairs S, -S that react with opposite signs. If the first-order term is zero at every optimal simplex, the second-order term decides, and it can always be made positive. For generic M there are finitely many optimal simplices, and they use different normal directions, so all of them can be treated at once.

## 0. Notation

n >= 2. `x·y` is the inner product. L is the space of l = (l_0,...,l_n) in (R^n)^{n+1} with Σ l_i = 0, and L° is the open set where l_1,...,l_n are linearly independent. Then any n of the l_i are independent; in particular the l_i are pairwise non-parallel, and Σ t_i l_i = 0 only if all t_i are equal.

A nondegenerate simplex S with vertices s_0,...,s_n has barycentric coordinates λ_i(x) = l_i·x + a_i, with Σ l_i = 0 and Σ a_i = 1. Here l is in L°, called the *gradient* of S. It is characterised by l_i·(s_j - s_k) = δ_ij - δ_ik, and it determines S up to translation; every l in L° occurs. Put

  D(l)(η) = Σ_i s_i·η_i, η in L (invariant under translating S, as Σ η_i = 0).

* (0.1) Σ_i l_i·s_i = Σ (1 - a_i) = n, so D(l)(l) = n.
* (0.2) D(l) is the differential at l of log|det(l_1,...,l_n)| on L. Indeed the dual basis of l_1,...,l_n is e_i = s_i - s_0, so the differential is Σ_{i>=1} e_i·η_i = Σ_{i>=0} s_i·η_i.

h_C(u) = max_{x in C} u·x is the support function.

**Lemma 1.** If S ⊂ C ⊂ h_r(S) then r >= Λ(S) := Σ_i h_C(-l_i).

*Proof.* Let p be the centre of the homothety. If v is in C, then v = p + r(y-p) with y in S, so λ_i(v) = (1-r)λ_i(p) + rλ_i(y) >= (1-r)λ_i(p). Take v_i in C with -l_i·v_i = h_C(-l_i), so h_C(-l_i) = a_i - λ_i(v_i) <= a_i - (1-r)λ_i(p). Summing gives Σ h_C(-l_i) <= 1 - (1-r) = r. ∎

So d(C,T) >= inf Λ(S) over nondegenerate simplices S ⊂ C. If C contains a ball of radius ρ about 0, then Λ(S) >= ρ Σ|l_i|. Hence {S ⊂ C : Λ(S) <= n+1} is compact: the l_i are bounded, and |det(l_1..l_n)| is bounded below because its inverse is the determinant of the bounded vectors s_i - s_0. Λ is continuous on it. So **it is enough to find C with Λ(S) > n for all nondegenerate S ⊂ C**: the infimum is then either at least n+1 or attained, hence > n.

**Lemma 2.** If S ⊂ C has gradient l, then for every η in L

  (1) Σ_i h_C(l_i + η_i) >= n + D(l)(η).

*Proof.* h_C(l_i+η_i) >= (l_i+η_i)·s_i. Sum and use (0.1). ∎

## 1. The symmetric body M

Let V be the space of even polynomials on R^n of degree <= 4n+4 modulo those vanishing on the unit sphere (finite-dimensional). For a in V put h_a(u) = |u|(1 + a(u/|u|)), h_a(0) = 0. It is even, positively 1-homogeneous and smooth off 0.

**Lemma 3 (interpolation).** If p_1,...,p_r (r <= 2n+2) are pairwise non-parallel, then V → (R^n)^r, b ↦ (∇(|u| b(u/|u|))(p_i))_i is onto.

*Proof.* The gradient is 0-homogeneous, so let |p_i| = 1. The gradient at p is b(p)p plus the tangential gradient of b. For fixed i choose w_j orthogonal to p_j with w_j·p_i ≠ 0 (j ≠ i), and set Q = Π_{j≠i}(w_j·x)². Q vanishes to second order at ±p_j and Q(p_i) ≠ 0. Multiplying Q by α(p_i·x)² + (p_i·x)(c·x), c orthogonal to p_i, gives an arbitrary 1-jet on the sphere at p_i and zero 1-jets at the other p_j. The degree is 2r <= 4n+4. ∎

Let V_0 be a small ball about 0 in V such that for a in V_0 the function h_a is convex, h_a(u) >= |u|/2, and its Hessian at each u ≠ 0 is positive definite on u^⊥ (the Hessian of |u| has this property, and it is stable under C²-small perturbation). So h_a is the support function of a centrally symmetric convex body M_a. The kernel of ∇²h_a(u) is exactly Ru. On L° define

  Φ_a(l) = Σ_i h_a(l_i),  Ψ_a(l) = Φ_a(l) - log|det(l_1,...,l_n)|.

By (0.2), l is critical for Ψ_a iff Σ(∇h_a(l_i) - s_i)·η_i = 0 on L, i.e. iff ∇h_a(l_i) - s_i does not depend on i, i.e. iff, after a translation of S,

  (2) s_i = ∇h_a(l_i) for all i.

By Euler's identity and (0.1), Φ_a(l) = n at a critical point. The critical set is invariant under l ↦ -l and under permutations of the indices.

**Proposition 4.** For almost every a in V_0:
(i) every critical point of Ψ_a on L° is nondegenerate;
(ii) if l, l' are critical and l'_j is parallel to l_i for some i, j, then l' is a permutation of l or of -l.

*Proof of (i).* Let Z = {(l,a) in L° x V_0 : dΨ_a(l) = 0}. dΨ_a(l) is affine in a, and by Lemma 3 (the l_i are pairwise non-parallel) and restriction of functionals from (R^n)^{n+1} to L, its linear part V → L* is onto. So Z is a smooth manifold of dimension dim V, and l is a nondegenerate critical point of Ψ_a iff (l,a) is a regular point of the projection Z → V. Apply Sard's theorem.

*Proof of (ii).* The l_i are pairwise non-parallel, and so are the l'_j. So "l'_j parallel to l_i" is a matching, and after permuting we may assume: for a nonempty set Q of q indices l'_i = t_i l_i (i in Q, t_i ≠ 0), and l'_j is not parallel to any l_i for j not in Q.

If q = n+1, then Σ t_i l_i = 0 forces all t_i = t, and Φ_a(l') = Φ_a(l) = n gives |t| = 1. So l' = ±l.

Let 1 <= q <= n. Let s, s' be the simplices given by (2). ∇h_a is odd and 0-homogeneous, so s'_i = σ_i s_i with σ_i = sign t_i, for i in Q. For fixed Q, σ let W be the set of pairs (s,s') of nondegenerate simplices with s'_i = σ_i s_i (i in Q). It is open in a Euclidean space of dimension N = n(n+1) + n(n+1-q). Let Y ⊂ W be the set where moreover l'_i is parallel to l_i for i in Q and l'_j is not parallel to any l_i for j not in Q. Y is semialgebraic. It has empty interior in W: take i in Q and j not in Q (so j ≠ i). The vector l'_i is normal to the facet of S' through the s'_m, m ≠ i. This facet contains s'_j and, as n >= 2, at least one further vertex, so moving s'_j slightly off its hyperplane changes the direction of l'_i, while l_i does not change. So dim Y <= N-1.

For (s,s') in Y, (2) for l and l' implies the n(n+1) + n(n+1-q) = N scalar equations ∇h_a(l_i) = s_i (all i), ∇h_a(l'_j) = s'_j (j not in Q). They are affine in a, and the 2n+2-q directions involved are pairwise non-parallel, so by Lemma 3 the solutions a form an affine subspace of V of codimension N. So the semialgebraic set of all ((s,s'),a) with (s,s') in Y and these equations has dimension <= (N-1) + dim V - N = dim V - 1, and its projection to V is a null set. There are finitely many (Q,σ). ∎

Fix a as in Proposition 4 and write h, M, Φ, Ψ. The critical set is compact in L°: Φ = n and h >= |·|/2 bound the l_i, and the s_i = ∇h(l_i) are bounded, so |det(l_1..l_n)| is bounded below. By (i) it is discrete, hence finite. Let l^1,...,l^K represent it modulo sign and permutation. By (ii) **the directions of all l^k_i (1<=k<=K, 0<=i<=n) are pairwise non-parallel.**

## 2. The odd perturbation

Fix k and write l = l^k. On L consider the symmetric bilinear forms

  A(η,ζ) = Σ_i ∇²h(l_i)[η_i,ζ_i],  B(η,ζ) = tr(X_η X_ζ), X_η = (l_1..l_n)^{-1}(η_1..η_n) (n x n matrices with these rows).

The second derivative of log|det| at l in directions η, η is -tr(X_η²), so H := A + B is the Hessian of Ψ at l. It is nondegenerate.

A >= 0, and A(η,η) = 0 iff every η_i is a multiple of l_i, iff η in Rl. Let L_0 = {η : D(l)(η) = tr X_η = 0}. Since tr X_l = n, L = Rl ⊕ L_0, and A is positive definite on L_0. As n >= 2, there is a traceless X with tr X² > 0 (diag(1,-1,0,..,0)), so B takes a positive value on L_0. Therefore the largest eigenvalue μ of B relative to A on L_0 is positive: there is v in L_0 with A(v,v) = 1 and B(v,η) = μA(v,η) for η in L_0. This also holds for η = l, both sides being 0 (A(v,l) = 0 as ∇²h(l_i)l_i = 0; B(v,l) = tr X_v = 0). So with g := A(v,·),

  (3) H(v,·) = (1+μ) g on L,  g(v) = 1,  g(l) = 0,  μ > 0.

Do this for each k, giving g^k, v^k, μ^k. Now choose an odd, positively 1-homogeneous function o, smooth off 0, with

  (4) Σ_i ∇o(l^k_i)·η_i = g^k(η) for η in L and k = 1,...,K.

This is possible: extend g^k to (R^n)^{n+1}, which prescribes the vectors ∇o(l^k_i), i.e. 1-jets of o on the sphere at finitely many pairwise non-antipodal, distinct points; use bump functions there and extend oddly.

Let O(l) = Σ o(l_i). By Euler, O(l^k) = g^k(l^k) = 0, and dO(l^k) = g^k. At -l^k: O(-l^k) = 0, dO(-l^k) = g^k (∇o is even), and A, B, H are the same as at l^k (h is even, B does not change under l ↦ -l). So (3) and (4) hold at -l^k with the same g, v, μ, and likewise after permuting indices.

For small ε > 0, h + εo is convex and >= |·|/4. Let C_ε be the convex body with this support function. For S ⊂ C_ε with gradient l,

  (5) Λ(S) = Φ(l) - εO(l).

## 3. Λ(S) > n for all S ⊂ C_ε, ε small

Suppose not. Then there are ε_j → 0 and S_j ⊂ C_{ε_j} with Λ(S_j) <= n. By the bounds of Section 0 (uniform in ε) we may assume S_j → S*, a nondegenerate simplex, with gradients l^{(j)} → l*. Then S* ⊂ M and Φ(l*) <= n. By (1) for M, Φ(l*+η) >= n + D(l*)(η) for all η in L. At η = 0 this gives Φ(l*) = n, so the difference of the two sides has a minimum at η = 0 and dΦ(l*) = D(l*), i.e. l* is critical for Ψ. So up to a permutation l* = ±l^k for some k. Use A, H, g, v, μ from there.

Drop the index j and write l = l* + x, x → 0. Subtract from (5) the bound n <= Φ(l+η) + εO(l+η) - D(l)(η), which is (1) for C_ε:

  Λ(S) - n >= Φ(l) - Φ(l+η) + D(l)(η) - ε(O(l) + O(l+η)).

Taylor's formula at l* (dΦ - D = dΨ, which vanishes at l* and has derivative H; O(l*) = 0, dO(l*) = g) gives, for η in L small,

  (6) Λ(S) - n >= -H(x,η) - ½A(η,η) - ε(2g(x) + g(η)) - R,
  |R| <= c( |x|²|η| + |x||η|² + |η|³ + ε|x|² + ε|η|² ),

with c independent of j.

*Step 1: |x| = O(ε).* Let ξ represent H(x,·) in a fixed inner product of L, so H(x,ξ) = |ξ|² >= c_1|x|², as H is nondegenerate. With η = -θξ and a small fixed θ > 0, (6) gives Λ(S) - n >= c_2|x|² - c_3 ε|x| - c_4(|x|³ + ε|x|²), c_2 > 0. As Λ(S) <= n and x → 0, |x| <= c_5 ε for large j.

*Step 2.* Put η = εtv with t bounded, and g(x) = εα, where |α| <= c_6 by Step 1. By (3), H(x,η) = εt(1+μ)g(x). So (6) gives

  (Λ(S) - n)/ε² >= -(1+μ)tα - ½t² - 2α - t - c_7 ε.

With t = -((1+μ)α + 1) the first four terms equal

  ½((1+μ)α+1)² - 2α = ½[(1+μ)²α² + 2(μ-1)α + 1] >= ½[1 - (μ-1)²/(1+μ)²] = 2μ/(1+μ)² > 0.

So Λ(S) > n for large j, a contradiction. By Section 0, d(C_ε,T) > n for all small ε > 0. ∎

## 4. Checks

* `check.py` is a floating-point test, not part of the proof. It takes a random even perturbation of the ball, finds the critical simplices by multi-start search, builds o from (4), and minimises Λ over simplices inscribed in C_ε. NUMERICS_PLACEHOLDER
* The argument includes n = 2, where a distance above 2 (triangle and regular pentagon, 1+√5/2) was known. For n = 1 it fails, as it must: there is no traceless X with tr X² > 0.
* Numerical remark, not proved: for n = 3 local searches suggest that the square antiprism conv{(cos jπ/2, sin jπ/2, 0), (cos(π/4+jπ/2), sin(π/4+jπ/2), 1)} has distance about 3.0293 to the tetrahedron. These searches only give upper bounds. The theorem does not depend on this.

## 5. What remains uncertain

* The proof has not been checked by a second person and is not machine-checked. `draft.lean` contains the formal statement, a checked reduction to the uniform bound Λ(S) >= c > n, and the closing quadratic inequality; the existence of the body is left as `sorry` there.
* Prior art: searched arXiv-related web results, GitHub and our copies of public trackers; no earlier solution was found. Zenodo, the Palomar registry and Semantic Scholar could not be opened.

## References

* arXiv:2611.21947 (source; Problem 8, Theorems 7, 10, 11, Corollary 3).
* Standard tools: Sard's theorem; dimension theory of semialgebraic sets (Bochnak, Coste, Roy, *Real Algebraic Geometry*).
* Read in part for prior art: arXiv:2603.18268, 2607.27041, 2607.03815, 2604.12692, 2510.20511, 2305.06427 (none treats distances above n).
