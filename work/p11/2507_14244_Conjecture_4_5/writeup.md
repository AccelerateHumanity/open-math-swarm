# Conjecture 4.5 of Bényi–Ćurgus: range of f_α for irrational α in (0,1)

**Source.** Á. Bényi, B. Ćurgus, *Floor, ceiling and the space between*, arXiv:2507.14244 (v3), Conjecture 4.5.

**Definition (1.2).** For α > 0 and n ∈ N = {1,2,...}: f_α(n) = ⌊α²n⌋ − ⌊α⌊αn⌋⌋.

**Statement.** For all irrational α ∈ (0,1), Range(f_α) = {0,1}.

**Verdict.** True. Complete proof below; also formalized in Lean 4 (`solution.lean`), accepted by the project checker
(id `own_arXiv_2507_14244_Conjecture_4_5_1790e982`; axioms propext, Classical.choice, Quot.sound).

## Proof

By Corollary 2.2 of the paper, 0 = f_α(1) and Range(f_α) ⊆ {0,1}. (Directly: α⌊αn⌋ ≤ α²n < α⌊αn⌋ + α < α⌊αn⌋ + 1.)
So we need one n ≥ 1 with f_α(n) ≥ 1. Put β = 1/α; β > 1 is irrational.

**Step 1 (reformulation).** Suppose there are integers k ≥ 1, m, n with

(∗)  m < βk,  β²k ≤ n < β(m+1).

Then n ≥ 1, m < βk ≤ αn < m+1, so ⌊αn⌋ = m; α²n ≥ k, so ⌊α²n⌋ ≥ k; and αm < k, so ⌊αm⌋ ≤ k−1.
Hence f_α(n) ≥ 1. It remains to find k, m, n satisfying (∗).

**Step 2 (setup).** Suppose (∗) has no solution. Then for all integers k ≥ 1, m, n:

(∗∗)  m < βk and n ≥ β²k imply n ≥ β(m+1).

Let a = ⌊β⌋ < β < a+1 and b = ⌊β²⌋.

**Step 3 (β² is an integer).** Apply (∗∗) with k = 1, m = a, n = β²: β² ≥ β(a+1), so β ≥ a+1, a contradiction.

**Step 4 (β² is not an integer).** Now b < β² < b+1. Apply (∗∗) with k = 1, m = a, n = b+1:

(1)  b+1 ≥ β(a+1).

Choose ε > 0 with ε ≤ a+1−β, ε ≤ β²−b and ε(1+β) ≤ β−1. By simultaneous approximation there are an integer
N ≥ 2 and integers p, q with |βN−p| < ε and |β²N−q| < ε. (The points ({βn},{β²n}) lie in a compact square, so a
subsequence is Cauchy; take the difference of two indices at least 2 apart.)

Apply (∗∗) with k = N−1 ≥ 1, m = p−a−1, n = q−b. The hypotheses hold:
p−a−1 < βN+ε−a−1 ≤ β(N−1), and q−b > β²N−ε−b ≥ β²(N−1). Therefore

(2)  q−b ≥ β(p−a).

Adding (1) and (2) gives q+1 ≥ β(p+1). But q < β²N+ε and p > βN−ε, so
β²N+ε+1 > β²N−βε+β, that is, ε(1+β) > β−1. This contradicts the choice of ε. ∎

**Idea.** With y_k = {−βk} and w_k = {−β²k}, (∗) is solvable for k exactly when w_k < βy_k. If w_k ≥ βy_k for both
k = 1 and the "reflected" index N−1, where y and w are nearly 1−y_1 and 1−w_1, then adding gives 1 ≥ β approximately,
which is false. No case distinction on the rational dependence of 1, α, α² is needed, and no Kronecker theorem.
The proof shows more: some k ∈ {1, N−1} always works, so an explicit n is bounded in terms of the return time N.

## Checks

`check.py` (exact integer arithmetic) takes the 2376 representations α = (a ± √d)/b in (0,1) with d < 40 nonsquare,
b ≤ 8, |a| ≤ 60. For the least k solving (∗) it confirms f_α(n) = 1 at n = ⌈β²k⌉ and, when n < 4000, that f_α is 0 at
every smaller argument. The largest n found is 9344. The proof does not depend on this computation.

## Prior art and what is uncertain

Web searches (title, authors, formula) found no earlier proof. The authors' 2026 follow-up, *Exact ranges of certain
generalized polynomials with rational parameters* (Ann. West Univ. Timisoara 62 (2026), no. 1, 60–71), is, according to
the search extracts, about rational parameters; its full text was not opened. The authors' web page on the paper
(faculty.curgus.wwu.edu/Papers/FloorCeiling.html) was seen only as an extract. GitHub issue search was rate-limited;
Zenodo, the Palomar registry and Semantic Scholar were unreachable. So novelty is not certain.
Conjectures 4.3 and 4.7 of the paper (α > 1) are not addressed here.

## Correction (December 25, 2026): not first

Artūras Dubickas had already proved this. *Difference between two floor functions*, Monatshefte für Mathematik 209 (2026), 613-635, online March 11, 2026,
https://doi.org/10.1007/s00605-026-02173-7, settles the conjectures of Bényi and Ćurgus for irrational parameters. The authors say so on page 1 of
*Exact ranges of certain generalized polynomials with rational parameters* (Ann. West Univ. Timisoara 62 (2026), 60-71). Our proof was found
independently and is checked in Lean, but it is not the first.

## References

- Á. Bényi, B. Ćurgus, Floor, ceiling and the space between, arXiv:2507.14244; Ann. West Univ. Timisoara 61 (2025).
