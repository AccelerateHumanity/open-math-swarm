# Širola's generalized Dumas–Eisenstein conjecture (arXiv:2402.14163): proof for all n

## Source
B. Širola, *A generalization of Dumas–Eisenstein criterion*, arXiv:2402.14163 (v2, May 2024). The Conjecture is in the Introduction. Theorem 0.1 proves it for n ≤ 7 (first kind) and n ≤ 6 (second kind).

## Statement (as in the paper; Definition 1.2 with Γ = ℕ₀, nontrivial as in Remark 1.3)
Let R be an integral domain. A **Dumas valuation of the first kind** is a map ω: R → ℕ₀ ∪ {−∞} with these properties: ω(x) ≥ 0 for x ≠ 0; ω(xy) = ω(x) + ω(y); ω(x) = −∞ iff x = 0; and ω(x+y) ≤ max(ω(x), ω(y)), with equality if ω(x) ≠ ω(y). A **Dumas valuation of the second kind** is a map ω: R → ℕ₀ ∪ {+∞} with the same properties, except that ω(x) = +∞ iff x = 0 and ω(x+y) ≥ min(ω(x), ω(y)), with equality if ω(x) ≠ ω(y). In both cases ω is nontrivial.

Let n > 1, φ_0, …, φ_n ∈ R, and assume:
- (A) ω(φ_n) = 0, ω(φ_0) = m ∈ ℕ (so m > 0), and gcd(n, m) = 1;
- either (B1) ω is of the first kind and nω(φ_j) ≤ (n−j)m for 1 ≤ j ≤ n−1, or (B2) ω is of the second kind and nω(φ_j) ≥ (n−j)m for 1 ≤ j ≤ n−1.

Then f = Σ φ_j X^j is not a product g·h with g, h ∈ R[X] both of degree ≥ 1.

## Verdict
**Proved for all n**, in both kinds. A Lean 4 / Mathlib formalization was accepted by the checker (id `own_arXiv_2402_14163_Conjecture_Introducti_20d179c4`, file `solution.lean`; axioms used: propext, Classical.choice, Quot.sound).

## Proof
**Step 1 (an additive valuation).** Let ε = +1 for the second kind and ε = −1 for the first kind. Define u(x) = ε·n·ω(x) ∈ ℤ for x ≠ 0, and u(0) = +∞. Then:
- u(xy) = u(x) + u(y);
- u(x+y) ≥ min(u(x), u(y)). In the first kind the sign flip turns "≤ max" into "≥ min".
- u(1) = 0, because ω(1) = 2ω(1).

So u is an additive valuation R → ℤ ∪ {∞}, and every finite value of u is divisible by n. The "equality" clauses of (D3) and the nontriviality assumption are not needed.

**Step 2 (weights).** Put c = εm, so gcd(n, c) = 1. For P = Σ a_i X^i define the weight wt_P(i) = u(a_i) + c·i, which is ∞ when a_i = 0.
- For f: wt_f(0) = εnm = nc, and wt_f(n) = 0 + cn = nc.
- For 1 ≤ j ≤ n−1, (B1) or (B2) gives exactly wt_f(j) ≥ nc. Example for the second kind: nω(φ_j) + mj ≥ (n−j)m + mj = nm.
- For j > n, wt_f(j) = ∞.

So min_j wt_f(j) = nc, and it is attained at j = 0 and at j = n.

**Step 3 (Gauss lemma at the extremal indices).** Let P ≠ 0 and let M_P = min_i wt_P(i). This is finite. Let i_0(P) be the least index attaining M_P and i_1(P) the greatest. Suppose f = gh with deg g = s ≥ 1 and deg h = t ≥ 1, so s + t = n.

The coefficient of X^k in gh is Σ_{i+j=k} a_i b_j, and each term has weight wt_g(i) + wt_h(j) ≥ M_g + M_h. By the ultrametric inequality:
- wt_f(k) ≥ M_g + M_h for every k;
- wt_f(k) > M_g + M_h for k < i_0(g) + i_0(h), since each term then has i < i_0(g) or j < i_0(h);
- wt_f(k) > M_g + M_h for k > i_1(g) + i_1(h), by the symmetric argument;
- wt_f(i_0(g) + i_0(h)) = M_g + M_h exactly, because one term attains the bound and all the other terms are strictly larger.

**Step 4 (contradiction).**
- From Steps 2 and 3, M_g + M_h = nc.
- Since wt_f(0) = nc is not > nc, we get i_0(g) + i_0(h) = 0, so i_0(g) = 0.
- Since wt_f(n) = nc is not > nc, we get i_1(g) + i_1(h) ≥ n. But i_1(g) ≤ s and i_1(h) ≤ t, so i_1(g) = s.

Hence wt_g(0) = wt_g(s), that is, u(a_0) = u(a_s) + cs. Both u-values are multiples of n, so n | cs. Since gcd(n, c) = 1, this gives n | s, which is impossible because 1 ≤ s ≤ n−1. ∎

(Equivalently: ω, or −ω for the first kind, extends to a ℤ-valued valuation of Frac(R). The Newton polygon of f is then one segment with no interior lattice points, so f is irreducible over Frac(R) by the classical Dumas criterion over valued fields. This is stronger than the claim. The paper cites that criterion ([Br, KhSa, MacL, PZ]) but never passes to Frac(R). Its remark that the general setting "cannot be simply deduced" from field results overlooks that a factorization in R[X] into factors of positive degree is also one in Frac(R)[X].)

## Lean
`solution.lean` defines `IsDumasValuationFirstKind` (values in `WithBot ℕ`), `IsDumasValuationSecondKind` (values in `ℕ∞`), `dumasPoly n φ = Σ_{i≤n} C(φ i) X^i`, and `Statement`, which covers both kinds, every universe-level integral domain R and every n > 1. It then proves `theorem solution : Statement`. Step 1 is `uFirst`/`uSecond` (built with `AddValuation.of`). Step 3 is `exists_extremal` plus `wt_mul_ge/gt_low/gt_high/eq`. Step 4 is `core`.

## Uncertainty / remarks
- The argument is short and classical, and it was machine-checked.
- The statement keeps the paper's standing nontriviality assumption and the (D3) equality clauses as hypotheses. The proof does not use either of them.
- Prior art: no later paper explicitly settling this conjecture was found. One web search was made, and its extracts showed only the paper itself and related Dumas-criterion papers: J. Singh, arXiv:2505.08549; Garg–Singh, arXiv:2511.21427.
- The GitHub lookups in `prior.py` hit rate limits. Zenodo, Semantic Scholar and Palomar were blocked, so those sources were not searched.
- The result is essentially a corollary of the known Dumas criterion over valued fields (e.g. Khanduja–Saha), applied to Frac(R).

## References
- B. Širola, arXiv:2402.14163.
- G. Dumas, J. Math. Pures Appl. 1906.
- S. K. Khanduja, J. Saha, on a generalization of the Eisenstein–Dumas criterion (valued fields).
