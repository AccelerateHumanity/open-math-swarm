# Simplex versus parallelotope and cross-polytope when n+1 is not a Hadamard number

**Source.** Problem 38 of *Banach-Mazur distance and related methods of comparing convex bodies*, arXiv:2611.21947v1.

> Problem 38. If M is either the parallelotope or the cross-polytope, derive reasonable estimates for d^ctr_BM(T,M) and d^cen_BM(T,M) for the dimensions n such that n+1 is not a Hadamard number, possibly appealing to the relative ubiquity of Hadamard numbers in the spirit of Theorem 27.

**Verdict.** Answered, for a question that is open-ended by its wording. Both distances are n + o(1), with an explicit bound that is always below n+1. The theorem below is proved in Lean 4 (`solution.lean`, accepted by the checker).

## Definitions

T is an n-simplex and cen is the centroid.

* d^ctr(C,M) = inf{λ > 0 : M ⊂ a(C) ⊂ h_λ(M)}, with a affine and h_λ the homothety of ratio λ about the centre of M (Definition 5).
* d^cen(C,D) = inf{λ > 0 : C ⊂ a(D) ⊂ h_λ(C), cen C = cen a(D) = cen h_λ(C)} (Definition 6).
* A Hadamard number is the order of a ±1 matrix with pairwise orthogonal rows.

Known from the paper: n ≤ d^ctr ≤ d^cen, with equality throughout if n+1 is a Hadamard number (Theorem 28), and d^ctr ≤ 2n−1.

## Theorem

Let n ≥ 1, N = n+1, and let M be a parallelotope or a cross-polytope.

1. For every Hadamard number h with N/2 ≤ h < N,

   n ≤ d^ctr(T,M) ≤ d^cen(T,M) ≤ n + 2 − N/h = n + (2h−N)/h.

2. Hence d^cen(T,M) < n+1 for every n. (Take h to be the largest power of 2 below N, if N is not a power of 2.)
3. d^cen(T,M) − n → 0 as n → ∞, through all n.

The bound improves as h approaches N/2 from above. It is not useful to take h close to N.

**Corollary (rates; not formalized, relies on cited work).**

* Du and Jiang (arXiv:2401.15381) state that a Hadamard matrix of order 2^t m exists for every odd m, with t = 6⌊(1/40) log₂ m⌋ + 10. The gap argument of Alexeev, Jasper and Mixon (arXiv:2511.14653, Lemma 5) then gives a Hadamard number in [x, x + O(x^{3/23})]. With x = N/2 this yields d^cen(T,M) ≤ n + O(n^{−20/23}).
* The gap O(x^{1/6}) that Brent and Osborn (arXiv:1211.3248) quote from Livinskyi gives n + O(n^{−5/6}).
* If the Hadamard conjecture holds, take h = 4⌈N/8⌉. Then 2h−N ≤ 7 and d^cen(T,M) ≤ n + 14/N.

## Proof

### Step 1. Reduction to a configuration

Suppose there are v_1,…,v_N and ℓ_1,…,ℓ_N in Rⁿ with

 (a) Σ_j v_j = 0, Σ_j ℓ_j = 0 and Σ_j v_j ℓ_jᵀ = I_n;
 (b) |v_{jk}| ≤ 1 for all j, k;
 (c) N‖ℓ_j‖₁ ≤ μ for all j.

Then d^cen(T,M) ≤ μ for both choices of M.

*Cube Q = [−1,1]ⁿ.* Let S = conv{v_j}. By (a) the v_j span Rⁿ linearly and sum to 0, so their affine span is Rⁿ. As there are n+1 of them, S is a nondegenerate simplex with centroid 0, and S ⊂ Q by (b). For x ∈ Q put c_j = 1/N + ℓ_j·x/μ. By (c), c_j ≥ 1/N − ‖ℓ_j‖₁/μ ≥ 0. By (a), Σc_j = 1 and Σc_j v_j = x/μ. So Q ⊂ μS. An affine map taking S to T gives T ⊂ a(Q) ⊂ h_μ(T), with all centroids equal to that of T.

*Cross-polytope.* Use v'_j = −(N/μ)ℓ_j and ℓ'_j = −(μ/N)v_j. Condition (a) persists, ‖v'_j‖₁ ≤ 1 by (c), and N ℓ'_j·x ≥ −μ whenever ‖x‖₁ ≤ 1 by (b). The same argument applies.

### Step 2. The cluster simplex

Let h be a Hadamard number with h < N ≤ 2h. Put R = N−h, let r be the largest power of 2 with r ≤ R, and let s = R−r, so 0 ≤ s < r. Split the N vertices into

* one big cluster of h vertices;
* r small clusters i = 1,…,r of size w_i, with w_i = 2 for i ≤ s and w_i = 1 otherwise. Thus Σw_i = R.

Take a Hadamard matrix H of order h and a Hadamard matrix Z of order r (Sylvester), both normalised to have first column 1. Use the coordinates

 Rⁿ = R^{h−1} ⊕ R^r ⊕ R^s, since (h−1)+r+s = N−1 = n.

Write H'_j for row j of H without its first entry, Z_i for row i of Z, e = (1,0,…,0) ∈ R^r, and u_i for the i-th unit vector of R^s.

| vertex | v | ℓ |
|---|---|---|
| big, j = 1..h | (H'_j ; −(1/h)Σ_i w_i Z_i ; 0) | (H'_j/h ; −e/N ; 0) |
| small, w_i = 1 | (0 ; Z_i ; 0) | (0 ; Z_i/r − e/N ; 0) |
| small, w_i = 2, two vertices | (0 ; Z_i ; ±u_i) | (0 ; Z_i/(2r) − e/N ; ±u_i/2) |

*Condition (b).* The only entries that are not 0 or ±1 are those of (1/h)Σw_i Z_i. They are at most R/h ≤ 1 in absolute value, because N ≤ 2h.

*Condition (a).* The columns of H' sum to 0, and ΣZ_i = r e. The v_j sum to 0 by construction. In the middle block the ℓ_j sum to −(h/N)e + Σ_i Z_i/r − (R/N)e = 0. For Σ v ℓᵀ:

* the first block is H'ᵀH'/h = I;
* the middle block is (1/N)(Σw_iZ_i)eᵀ from the big cluster, plus Σ_i Z_iᵀZ_i/r − (1/N)(Σw_iZ_i)eᵀ from the small ones, which is I;
* the last block is 2·(1/2)·I = I;
* the mixed blocks vanish, by the column sums of H' and the signs ±u_i.

*Condition (c).*

* Big cluster: N((h−1)/h + 1/N) = N + 1 − N/h = n + 2 − N/h.
* Small cluster: since r w_i ≤ 2r ≤ 2R ≤ N, the first coordinate of Z_i/(r w_i) − e/N is nonnegative. The ℓ₁ norm of that block is therefore 1/w_i − 1/N. For w_i = 1 this gives N(1 − 1/N) = n. For w_i = 2 it gives N(1/2 − 1/N) + N/2 = n.

Since N ≤ 2h we have n ≤ n+2−N/h, so (c) holds with μ = n+2−N/h. This proves part 1.

If N itself is a Hadamard number, v_j = H'_j and ℓ_j = H'_j/N give μ = n, which is Theorem 28.

### Step 3. The lower bound

Let T ⊂ K ⊂ h(T), with K symmetric about p and h a homothety of ratio λ > 0 and any centre c. Let λ_i be the barycentric coordinates of T with vertices v_i. The point 2p−v_i lies in K, so λ_i(2p−v_i) = 2λ_i(p) − 1 ≥ (1−λ)λ_i(c). Summing over the n+1 indices gives 2 − (n+1) ≥ 1−λ, that is λ ≥ n. For d^ctr apply this to the simplex a(T) ⊂ h_λ(M) ⊂ h_λ(a(T)). Finally d^ctr ≤ d^cen is Corollary 4 of the paper.

### Step 4. The limit

Products of Hadamard numbers are Hadamard numbers, and 2 and 12 are Hadamard numbers. Since log 12/log 2 is irrational, for every ε > 0 there are P and Q, one a power of 2 and the other a power of 12, with 1 < P/Q ≤ 1+ε. Choose K with (P/Q)^K ≥ 2. The numbers 2^t Q^{K−m}P^m (0 ≤ m ≤ K, t ≥ 0) are Hadamard numbers, and they meet [x,(1+ε)x] for every x ≥ Q^K. With x = N/2 this gives a Hadamard h with N/2 ≤ h ≤ (1+ε)N/2, so 2 − N/h ≤ 2 − 2/(1+ε) ≤ 2ε. ∎

## Checks

* `verify.py` builds the simplex in exact rational arithmetic and checks (a), (b), (c), the identity ℓ_i·v_j = δ_ij − 1/N, and that the maximum in (c) equals n+2−N/h. It passed for all 162 pairs (N,h) with 3 ≤ N ≤ 60, h < N ≤ 2h, and h in {1,2,4,8,12,16,20,24,32,40,44,48,60,64}.
* For n = 2 the bound is 5/2, the value the paper gives for the centroid distance of triangle and parallelogram.
* `solution.lean` was accepted by the checker (axioms: propext, Classical.choice, Quot.sound). It covers parts 1–3, the chain n ≤ d^ctr ≤ d^cen, and equality when n+1 is a Hadamard number, for all simplices and for all affine images of the cube and of the standard cross-polytope. The centroid is the Lebesgue average.

## Relation to earlier work

* The survey 2611.21947 does not appear to use the work of Nevskii and Ukhalov on ξ_n, the least σ with S ⊂ Q ⊂ σS, where S is a simplex in the cube Q and the homothety is about the centroid of S. They have n ≤ ξ_n < n+1 (see arXiv:2402.11611, Section 2). There the centroid of S need not be the centre of the cube, so ξ_n ≤ d^cen(T,Q), and the upper bound for ξ_n does not transfer directly. The theorem above also gives ξ_n − n → 0. I did not find this stated in the parts of their papers I searched.
* They proved ξ_5 = 5 and ξ_9 = 9 (arXiv:1709.06068), and that S ⊂ Q ⊂ nS forces the two centroids to coincide (Theorem 2 there). Hence d^ctr = d^cen = n for n = 5 and n = 9, although 6 and 10 are not Hadamard numbers. This suggests a negative answer to Problem 25 of the survey. It rests on their theorems, which I did not re-prove.
* Alexeev, Jasper and Mixon (arXiv:2511.14653) construct nearly flat orthogonal matrices. That route would give only n + o(n) here.

## What remains open or uncertain

* The exact values are not determined, and the bound is not claimed to be sharp. It is not sharp for n = 5 and n = 9.
* The rates in the corollary rely on the cited gap results, which were read but not checked. Livinskyi's thesis was not opened; his result is quoted from Brent and Osborn.
* "Reasonable estimates" is a matter of judgement, so whether the problem counts as settled is for its authors to say.
* The search for prior solutions was incomplete. Zenodo, the Palomar registry and Semantic Scholar were blocked, and some GitHub searches hit rate limits. One GitHub hit naming the survey (open-math-agents pull request 329898, titled as a problem on the P_λ system) could not be opened.

## References

* arXiv:2611.21947, Definitions 5–7, Theorems 19, 27, 28, Corollary 4, Problems 25 and 38.
* M. Nevskii, arXiv:2402.11611; M. Nevskii and A. Ukhalov, arXiv:1709.06068.
* C. Du and Y. Jiang, arXiv:2401.15381.
* B. Alexeev, J. Jasper and D. G. Mixon, arXiv:2511.14653.
* R. P. Brent, J. H. Osborn and coauthors, arXiv:1211.3248 (quoting I. Livinskyi, M.Sc. thesis, University of Manitoba, 2012).
