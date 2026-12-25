# Conjecture 7.9 (a), (b) of arXiv:2604.02964 is false

**Source.** A. Hardt, R. Hodges, H. Yin, *The record statistic and forward stability of Schubert products*, arXiv:2604.02964v2, Conjecture 7.9 (record-sparse regime), parts (a) and (b).

**Statement.** As n → ∞: (a) for u, v independent and uniform in Av_n(231), E[FS(u,v)] = 2n − 5 + o(1); (b) the same for Av_n(132).

**Verdict.** Both parts are false: liminf (E[FS(u,v)] − 2n) ≥ −5 + 1/16. More precisely, E[FS(u,v)] − 2n converges to a constant c with c ≥ −4.9375; numerically c ≈ −4.921622. Parts (c), (d), (e) of the conjecture are not addressed.
The leading behaviour 2n + O(1) in the conjecture is right; only the constant −5, which the authors read off from Monte Carlo experiments, is wrong.

## Definitions

w ∈ S_n is extended by fixed points. Position j is a record of w if w(i) < w(j) for all i < j; χ_j(w) = 0 if j is a record and 1 otherwise; Λ_i(w) = Σ_{j≥i} χ_j(w); FS(w) = min{m ≥ 1 : w ∈ S_m}. By the theorem of Hardt and Wallach (formula (1.2) of the paper)

FS(u,v) = max_{1 ≤ i ≤ 1+max(FS(u),FS(v))} Y_i, where Y_i = Λ_i(u) + Λ_i(v) + i − 1.

This formula is the only input about Schubert polynomials. Write R(w) for the number of records among the positions 1..n, C_n for the Catalan numbers, and A = Av_n(231) or Av_n(132), so |A| = C_n.

## Proof that (a) and (b) are false

**Step 1 (decomposition).** Let w ∈ A, n ≥ 1, w = u n v with n the maximum. For 231, every letter of u is smaller than every letter of v; for 132, every letter of u is larger. So w corresponds bijectively to a pair (u', v') of words of permutations in the same class, of sizes k and n−1−k for some 0 ≤ k ≤ n−1. The records of w are those of u' and the position k+1.

**Step 2 (mean number of records).** Let S_n = Σ_{w∈A} R(w). Then S_n + C_n = C_{n+1}. It is true for n = 0. By Step 1 and induction,
S_n = Σ_k (S_k + C_k) C_{n−1−k} = Σ_{k=0}^{n−1} C_{k+1} C_{n−1−k} = C_{n+1} − C_0 C_n.
Since C_{n+1}/C_n = 2(2n+1)/(n+2), E[R] = 3n/(n+2) < 3.

**Step 3 (position 2).** For n ≥ 2 let Q_n be the number of w ∈ A for which position 2 is a record. Then Q_n = C_{n−1}. By Step 1, the term k = 0 contributes 0, k = 1 contributes C_{n−2}, and k ≥ 2 contributes Q_k C_{n−1−k} = C_{k−1} C_{n−1−k}; the sum is Σ_{j=0}^{n−2} C_j C_{n−2−j} = C_{n−1}. As C_n ≤ 4C_{n−1}, position 2 is a record with probability at least 1/4.

**Step 4 (pointwise bound).** Y_1 = 2n − R(u) − R(v). Position 1 is always a record, so Y_2 = Y_1 + 1, and i = 2 is always allowed. If position 2 is a record of both u and v, then Y_3 = Y_1 + 2, and i = 3 is allowed as soon as max(FS(u), FS(v)) ≥ 2, that is, unless u = v = id. Hence

FS(u,v) ≥ 2n − R(u) − R(v) + 1 + [2 is a record of u and of v] − [u = v = id].

**Step 5.** Average over independent u, v:
E[FS(u,v)] ≥ 2n − 6n/(n+2) + 1 + (C_{n−1}/C_n)² − 1/C_n² ≥ 2n − 5 + 1/16 − 1/C_n².
For n ≥ 4, C_n ≥ 14, so E[FS(u,v)] − (2n − 5) > 1/32. It does not tend to 0. ∎

## The limit exists (supplement, not formalized)

**Proposition.** E[FS(u,v)] − 2n → c = −6 + E[D], where D ≥ 1 is defined below. In particular c ≥ −5 + 1/16.

*Limit law of the records.* Let r_1 = 1 < … < r_k be the records of w and g_t = r_{t+1} − r_t − 1 (r_{k+1} = n+1). By Proposition 8.1 of the paper (or Step 1), the number of w ∈ A with these gaps is ∏ C_{g_t}. Put p_g = C_g / 4^{g+1}; then Σ_g p_g = 1/2. Fix finite sequences (g_1,…,g_m), (h_1,…,h_l). As C_{n−j}/C_n → 4^{−j}, the probability that the gap sequence is (g_1,…,g_m, G, h_1,…,h_l), with G determined by n (and larger than all others for large n), tends to (1/4) ∏ p_{g_s} ∏ p_{h_s}. These limits add up to (1/4)·(Σ_m 2^{−m})² = 1, so no mass is lost and the pair of sequences converges in law (Scheffé). The sequence before G has limit law (1/2)∏ p_{g_s}: gaps are drawn from p, and before each one the process stops (the giant gap starts) with probability 1/2.

*The maximum.* Let W_i = Σ_{j<i} (1 − χ_j(u) − χ_j(v)), so Y_i = 2n − R(u) − R(v) + W_i. Let T(u), T(v) be the last record before the giant gap, and fix the finite sequences on both sides of the giant gaps of u and v. While exactly one giant gap is running the increments are ≤ 0; while both are running, for n − O(1) steps, they are −1; after that O(1) positions remain. So for large n the maximum is attained at some i ≤ min(T(u),T(v)) + 1, and all these i are allowed. It equals D = max_{1≤i≤min(T(u),T(v))+1} W_i, a function of the two sequences before the giant gaps. Thus (FS(u,v) − 2n) converges in law to −R(u) − R(v) + D under the limit law.

*Uniform integrability.* 0 ≤ max W_i ≤ R(u), as W increases only at common records. The number of w ∈ A with k records is N_k = [x^{n−k}] C(x)^k = k/(2n−k)·binom(2n−k, n), and N_{k+1}/N_k = ((k+1)/k)·(n−k)/(2n−k−1) ≤ (k+1)/(2k). So P(R = k) ≤ k 2^{−(k−1)}, uniformly in n, and FS(u,v) − 2n is uniformly integrable. As E[R] → 3, the limit of the means is −6 + E[D].

*Value.* D ≥ 1 because position 1 is a common record. D ≥ 2 if position 2 is one too, that is, if the giant gap is not the first gap and g_1 = 0, for both u and v; this has probability p_0² = 1/16. A floating-point dynamic programme over the two renewal processes (`limit.cpp`) gives c = −4.921622254 (stable from horizon 21 up to horizon 256). This value is numerical, not proved.

## Checks

`check.py`: brute force over all permutations for n ≤ 8 and both patterns confirms |A|, S_n, Q_n, the pointwise inequality of Step 4 for every pair, and equality of the means for the two patterns. It also computes the maximum over all i ≤ n+1 exactly from the product formula; this can exceed FS(u,v) only for pairs with max(FS(u),FS(v)) < n.

| n | E[FS] − 2n (exact, brute force) | with all i ≤ n+1 |
|---|---|---|
| 4 | −2.8316 | −2.7500 |
| 6 | −3.3392 | −3.3195 |
| 8 | −3.6636 | −3.6589 |
| 20 | | −4.3589 |
| 40 | | −4.6279 |
| 80 | | −4.7714 |

Convergence is slow (the term −6n/(n+2) alone is −6 + 12/(n+2)), and the limit differs from −5 by only about 0.08.

## Lean

`solution.lean` defines permutations' records, Λ_i, FS(w), FS(u,v) by formula (1.2), the two avoidance classes and the mean, states the conjecture as `Statement := PartA ∧ PartB`, and proves `¬ PartA`, `¬ PartB` and `¬ Statement`. FS(u,v) is *defined* there by formula (1.2) and not through Schubert polynomials. That the two agree is the theorem of Hardt and Wallach; the authors' own Lean repository lists it as formalized.

## Prior art and what was not searched

No proof or refutation found by GitHub search (one of three search phrases, the Lean name `Avoiding231Asymptotic`, hit a rate limit), a local collection of trackers of solved problems, or web search. The authors' repository only states the conjecture. Not reachable from here: Zenodo, the Palomar registry, Semantic Scholar, the live arXiv listing.

## References

- A. Hardt, R. Hodges, H. Yin, arXiv:2604.02964.
- A. Hardt, D. Wallach, *When do Schubert polynomial products stabilize?*, arXiv:2412.06976 (formula (1.2); cited through the paper above, not read separately).
- github.com/rhodges-math/schubert-forward-stability.
