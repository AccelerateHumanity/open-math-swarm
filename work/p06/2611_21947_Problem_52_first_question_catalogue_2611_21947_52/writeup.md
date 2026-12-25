# arXiv:2611.21947, Problem 52, first question: large distance to the ball gives a simplex-like projection of dimension about sqrt(n)

## Source and statement

Source: *Banach-Mazur distance and related methods of comparing convex bodies*, arXiv:2611.21947, Section 11, Problem 52:

> Does there exist a sequence k_n -> infinity such that if C in C^n verifies d_BM(C,B) = Omega(n), then there is C', a k_n-dimensional affine image of C, such that d_BM(C',T^{k_n}) = O(1)? Is it possible to have k_n = Omega(n)?

Conventions (Definition 1 of the paper):
- C^n is the set of convex bodies in R^n (compact, convex, nonempty interior).
- d_BM(C,D) = inf{ λ : D ⊂ a(C) ⊂ h_λ(D) }, where a is an affine bijection and h_λ is a homothety with ratio λ > 0.
- as(C) = inf{ λ > 0 : -C lies in a translate of λC } (formula (19)).
- T^k is the k-simplex. Below I use the model T = {y in R^k : y >= 0, sum y_i <= 1}.

How I read the first question: there is one sequence k_n -> infinity such that for every α > 0 there is a constant D(α) with the following property. For every n and every C in C^n with d_BM(C,B) >= αn, there is an affine map A : R^n -> R^{k_n} such that A(C) is a convex body and d_BM(A(C), T^{k_n}) <= D(α).

## Verdict

**The first question has a positive answer.** The theorem below gives k_n of order sqrt(n), and k_n = floor(n^{1/4}) works uniformly in α with D(α) = 64/α^4. **The second question (k_n = Omega(n)) is still open.** This argument cannot go past sqrt(n).

**Theorem.** Let 0 < α <= 1 and let C be in C^n with d_BM(C,B) >= αn. Then for every integer k with 1 <= k <= α² sqrt(n)/8, there is an affine map A : R^n -> R^k such that

  z + ρT ⊂ A(C) ⊂ T for some z, with ρ = α²/16.

In particular A(C) is a convex body and d_BM(A(C), T^k) <= 16/α².

(If d_BM(C,B) >= αn then α <= 1, because d_BM(C,B) <= n by John's theorem.)

**Corollary (first question).** Take k_n = floor(n^{1/4}). Fix α. If n >= (8/α²)^4, then k_n <= α² sqrt(n)/8, and the theorem gives distance <= 16/α². If n < (8/α²)^4, then k_n < 8/α². Take any surjective affine map onto R^{k_n} (for example a coordinate projection). Its image K is a convex body, and

  d_BM(K,T) <= d_BM(K,B) · d_BM(B,T) <= k_n · k_n < 64/α^4,

by John's theorem and the multiplicative triangle inequality. So D(α) = 64/α^4 works for all n. The same argument works for any k_n -> infinity with k_n = o(sqrt n). If the sequence may depend on α, then k_n = floor(α² sqrt(n)/8) works directly.

## Proof of the theorem

### Step 1: asymmetry is large
Theorem 53 of the paper (Brandenberg, González Merino and Grundbacher, ref. [45] there) says d_BM(C,B) <= sqrt(n · as(C)). Hence s := as(C) >= α² n. Also s >= 1.

### Step 2: contact data
Translate C so that 0 is a Minkowski center, that is, -C ⊂ sC. Then 0 lies in int C. Indeed, if 0 were on the boundary, there would be a nonzero linear functional f with f <= 0 on C. Then f >= 0 on -C ⊂ sC, so f = 0 on C, which is impossible because C has nonempty interior.

Minimality of s means that -C is optimally contained in sC: no translate of ρ·sC with ρ < 1 contains -C. By the optimal containment criterion (Brandenberg–König, *No dimension-independent core-sets in containment under homothetics*, DCG 49 (2013), Theorem 2.3), there are m+1 <= n+1 points p_i in -C ∩ ∂(sC), and outer normals a_i of sC at p_i, with 0 in conv{a_i}.

Set f_i := a_i / h_C(a_i). Here h_C(a_i) > 0 because 0 is in int C. Write x_i := -p_i, which lies in C. Then:
- sup_C f_i = 1;
- f_i(x_i) = -s;
- f_i >= -s on C, because -C ⊂ sC;
- there are weights λ_i >= 0 with sum λ_i = 1 and sum λ_i f_i = 0.

### Step 3: a map into a simplex
Define the affine map P : R^n -> R^{m+1} by P_i(x) = λ_i (1 - f_i(x)). For x in C:
- P_i(x) >= 0;
- sum_i P_i(x) = 1 - sum_i λ_i f_i(x) = 1;
- P_i(x) <= λ_i (1+s).

Since P_i(x_i) = λ_i(1+s) and P_i(x_i) <= 1, we get λ_i <= 1/(1+s). Also P(0) = λ.

Put c := α²/2 and J := { j : λ_j (1+s) >= c }. The indices outside J have total weight less than (m+1)c/(1+s) <= (n+1)c/(1+s). Each index in J has weight at most 1/(1+s). Hence

  |J| > (1+s) - (n+1)c >= 1 + α² n - (α²/2)(n+1) >= α² n/2.

For j in J, write p_j := P(x_j). This is a probability vector with p_j(j) = λ_j(1+s) >= c.

### Step 4: a nearly diagonal subfamily (Caro–Wei)
Put ε := c/4 and τ := ε/k. Build a directed graph on J with an edge j -> l (j ≠ l) whenever p_j(l) > τ. Each row p_j sums to 1, so each out-degree is less than 1/τ = k/ε. The underlying undirected graph therefore has average degree less than 2k/ε. By Caro–Wei and convexity, it has an independent set of size at least |J|/(1 + 2k/ε).

Now check that this is at least k. We have k <= α² sqrt(n)/8. Then 2k²/ε = 16k²/α² <= α² n/4, and k <= α² n/4. Together these give k + 2k²/ε <= α² n/2 < |J|. So we can choose S ⊂ J with |S| = k and p_j(l) <= τ for all distinct j, l in S.

### Step 5: the projection and the inner simplex
Let A := (P_l)_{l in S}, a map from R^n to R^k. Then A(C) ⊂ T, because the coordinates are >= 0 and sum to at most 1.

Put q_0 := A(0) = (λ_l)_{l in S} and q_j := A(x_j) for j in S. Let M be the k×k matrix with columns q_j - q_0. Its entries are:
- diagonal: d_j := M_jj = λ_j(1+s) - λ_j = λ_j s, so c/2 <= c·s/(1+s) <= d_j <= 1;
- off-diagonal: |M_lj| <= max(τ, 1/(1+s)) = τ. The equality holds because k <= ε(1+s): from k >= 1 we get α² sqrt n >= 8, so α² sqrt(n)/8 <= α^4 n/8 <= ε(1+s).

Write M = (I+F)D with D = diag(d_j). Then |F_lj| <= τ/d_j <= δ/k, where δ := 2ε/c = 1/2, and F has zero diagonal. By induction, |(F^r)_{lj}| <= k^{r-1}(δ/k)^r = δ^r/k. Hence (I+F)^{-1} = I + G with

  |G_lj| <= sum_{r>=1} δ^r / k <= 2δ/k = 1/k.

Put v_j := M^{-1} e_j = D^{-1}(e_j + G e_j). Then:
- for l ≠ j: |v_j(l)| <= (1/k)/(c/2) = 2/(ck);
- v_j(j) >= 1 - 1/k >= 0 (for k = 1, G = 0);
- sum_l |v_j(l)| <= (2/c)(1 + k·(1/k)) = 4/c.

Let b := (1/(2k))·(1,...,1), which lies in T, and let ρ := c/8. Then b + ρv_j lies in T:
- coordinate l ≠ j: 1/(2k) - (c/8)(2/(ck)) = 1/(4k) >= 0;
- coordinate j: nonnegative;
- coordinate sum: at most 1/2 + (c/8)(4/c) = 1.

So z := q_0 + Mb and z + ρe_j = q_0 + M(b + ρv_j) all lie in q_0 + M(T) = conv{q_0, q_j} ⊂ A(C). Hence z + ρT ⊂ A(C) ⊂ T, with ρ = c/8 = α²/16. This gives d_BM(A(C),T) <= 16/α². QED.

## Checks
- `check_lemma.py` tests Step 5 numerically on 20000 random and extremal instances (k up to 29, entries pushed to the extreme values allowed). The containment slack was always positive, with minimum 0.016.
- Each inequality in Steps 3–5 was re-derived by hand.
- Theorem 53 is used as the paper states it. The optimal containment criterion is a standard published result (Brandenberg–König 2013, Thm 2.3). It can also be proved directly by a separation argument: if 0 were not in the convex hull of the compact set of normalized contact normals, moving the center slightly would decrease s.

## What remains uncertain or open
- The first question is now verified in Lean (see below), so it does not depend on the cited theorems. The explicit constants 16/α² and 64/α⁴ and the range k <= α² sqrt(n)/8 come only from the hand proof above; the Lean file has other constants and k_n = floor(n^{1/4}).
- The second question (k_n = Omega(n)) is untouched. In this extraction the Caro–Wei step is the bottleneck: it can only guarantee a nearly diagonal block of size about sqrt(|J|).
- Prior art: our prior.py lookup found nothing (GitHub was partly rate-limited; Zenodo, Palomar and Semantic Scholar were blocked and not searched). Web searches found no result on this question. Of arXiv:2607.27041 only the section on the distance to the ball was read, plus a keyword search of the rest.

## Lean
`solution.lean` proves the first question completely; the checker printed PASS with id
`own_arXiv_2611_21947_Problem_52_first_ques_aafa24db` (axioms: propext, Classical.choice, Quot.sound).
The Banach-Mazur distance is defined there as an infimum in [0, ∞], so an empty infimum is ∞ and the bounds are not vacuous.

The formal proof is self-contained and differs from the argument above in several steps. With α replaced by min(α,1),
put c = α²/4 and k_n = floor(sqrt(floor(sqrt n))).

1. **Löwner position, without John's decomposition.** Take an affine a with a(C) ⊂ B and |det| maximal (compactness).
   For a unit vector u with -g <= <u,x> <= h on K = a(C), add ε(h-t)(t+g) >= 0, t = <u,x>, to 1 - |x|² >= 0. This gives an
   ellipsoid containing K, and comparing volumes as ε -> 0 gives hg >= 1/n.
2. **d_BM(C,B) <= sqrt(ns)** if some p has p + (p-x)/s in C for all x in C, s >= 1. This is Theorem 53. With p' = a(p),
   γ = <u,p'> and ρ = (1+s)/(2s), the inclusion gives g <= sh - (1+s)γ, hence 1/n <= hg <= s(h-ργ)². So the ball
   of radius 1/sqrt(ns) about ρp' lies in K. The centre ρp' is the one used in Lemma 4.1 of arXiv:2607.27041.
3. **Contact data by Helly's theorem.** For s = 2cn = α²n/2, step 2 excludes such a p, so the compact convex sets sC + x
   (x in C) have no common point. By Helly, at most n+1 of them, for points x_i, have none. Separating their product
   from the diagonal and normalising gives affine g_i >= 0 on C with Σ g_i = 1 and Σ g_i(x_i) > 1+s. No weights λ_i and no
   Minkowski centre are needed.
4. **Counting.** At least cn indices have g_i(x_i) >= c. A greedy independent set replaces Caro-Wei and gives k+1 indices
   with g_l(x_j) <= c/(4k) for l ≠ j, provided k⁴ <= n and k >= 18/c².
5. **Inverse map.** One of the k+1 points serves as the apex q_0. Let M have columns q_j - q_0. A direct a priori estimate for
   Mw = y - q_0 (no Neumann series) shows that A = M^{-1}(q - q_0) satisfies T ⊂ A(C) ⊂ t + (13/c)T. So the distance is
   at most 13/c = 52/α².
6. **Small k.** If k < 18/c², step 1 applied to a coordinate projection of C gives (1/(k+1))B ⊂ K' ⊂ B, hence distance at
   most 2(k+1)². So D = max(13/c, 2(18/c²+1)²) works.

`draft.lean` is the earlier statement-only draft.

## References
- R. Brandenberg, B. González Merino, F. Grundbacher, arXiv:2607.27041, Lemma 4.1.
- arXiv:2611.21947, Theorem 53, Problem 52.
- R. Brandenberg, B. González Merino, F. Grundbacher (ref. [45] of the survey): d_BM(K,B) <= sqrt(n · as(K)).
- R. Brandenberg, S. König, No dimension-independent core-sets in containment under homothetics, Discrete Comput. Geom. 49 (2013).
- Y. Caro (1979), V. Wei (1981): lower bound on the independence number.
