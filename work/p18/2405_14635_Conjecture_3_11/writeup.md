# Defective Kreweras numbers: proof of Conjecture 3.11 of arXiv:2405.14635

**Source.** R. E. Garcia, P. E. Harris, A. Moon, A. Ortiz, L. J. Quesada, C. M. Rivera Sánchez, D. A. Williams II, A. N. Wilson, *The Defective Parking Space and Defective Kreweras Numbers*, arXiv:2405.14635 (v4, 25 March 2026), Conjecture 3.11; definitions 2.4 and 3.4.

**Verdict.** True. Complete proof below, also formalized in Lean 4 (`solution.lean`).

## Statement

Let m, n ≥ 1, d ≥ 0, and let λ be a partition of m with k parts, μ_i of them equal to i. Krew_{d,n}(λ) is the number of weakly increasing x ∈ [n+1]^m whose run lengths are the parts of λ in some order and with max(max_j (x_j − j), 0) = d. If n ≥ d + m − 1, then

Krew_{d,n}(λ) = (m + dk)/(m + d) · 1/(m + d + 1) · (m + d + 1)! / ((m + d + 1 − k)! μ_1! ⋯ μ_m!).

## Proof

Write W(λ) = ∏ μ_i!. Let N_{≤d}(λ) count the tuples of the definition with x_j ≤ j + d for all j.

**Step 1 (compositions).** A weakly increasing x is determined by α_i = #{j : x_j = i}, 1 ≤ i ≤ n+1. Every weak composition α of m into n+1 parts occurs, and the run lengths of x are the nonzero α_i. For m + d ≤ n + 1,

x_j ≤ j + d for all j ⇔ α_1 + … + α_t ≥ t − d for all 0 ≤ t ≤ m + d. (∗)

(⇒) Let c = #{j : x_j ≤ t}. If c < t − d, then c < m, since t ≤ m + d. So x_{c+1} exists and x_{c+1} ≥ t + 1 > c + 1 + d, a contradiction.
(⇐) If x_j ≥ j + d + 1, take t = j + d ≤ m + d. All entries that are ≤ t have index < j, so the partial sum is at most j − 1 < t − d, a contradiction.

**Step 2 (count).** Let L ≥ m + d, and let F_L(d, λ) be the number of weak compositions α of length L with nonzero parts λ satisfying (∗). Claim:

F_L(d, λ) = (d + 1)(m + d)! / ((m + d + 1 − k)! W(λ)).

Induct on L. If λ is empty, only α = 0 occurs, and both sides are 1. Otherwise m ≥ 1. The case t = 1 of (∗) says that the first entry v satisfies d + v ≥ 1. Deleting v gives a bijection between the α with first entry v and the compositions counted by F_{L−1}(d + v − 1, λ∖v), where λ∖0 = λ: the condition at t for α is the condition at t − 1 for the rest, and (m − v) + (d + v − 1) = m + d − 1 ≤ L − 1. Put K = m + d and C = (K − 1)! / ((K + 1 − k)! W(λ)). By induction:

* for a part v ≥ 1 of λ, W(λ) = μ_v W(λ∖v), and the contribution is (d + v)(K − 1)! / ((K − (k − 1))! W(λ∖v)) = C μ_v (d + v);
* for v = 0 (allowed only if d ≥ 1) the contribution is d (K − 1)! / ((K − k)! W(λ)) = C d (K + 1 − k), which is also right (zero) for d = 0.

Since Σ_v μ_v (d + v) = dk + m, the total is C (dk + m + dK + d − dk) = C (K + dK) = (d + 1) K · C, as claimed.

By Step 1, N_{≤d}(λ) = F_{n+1}(d, λ) whenever n + 1 ≥ m + d.

**Step 3 (exact defect).** For d = 0, Krew_{0,n}(λ) = N_{≤0}(λ) = m!/((m + 1 − k)! W(λ)), which is the formula. For d ≥ 1 the hypothesis also covers d − 1, so with K = m + d

Krew_{d,n}(λ) = N_{≤d} − N_{≤d−1} = [(d + 1) K − d (K + 1 − k)] · (K − 1)! / ((K + 1 − k)! W(λ)) = (m + dk)(m + d − 1)! / ((m + d + 1 − k)! W(λ)).

This equals the claimed expression, because (m + d + 1)!/((m + d)(m + d + 1)) = (m + d − 1)!. ∎

The count in Step 2 is of the kind usually obtained from the cycle lemma (Dvoretzky–Motzkin, Raney); the induction above is self-contained.

## Verification

* `check.py` enumerates all tuples straight from the definition and compares both the conjectured formula and the formula for N_{≤d}, for every partition of every m ≤ 8, with n up to m + 5 (m ≤ 6) or m + 2 (m = 7, 8) and all d ≤ n − m + 1. All 1181 cases (m, n, d, λ) agree.
* `solution.lean` states the conjecture as `Swarm.Statement` and proves it following the steps above.

## Prior art and what remains uncertain

The mathematics has no known gap. Novelty is less certain. Version 4 of the paper still lists a proof as future work, and web searches by title, authors and content found no proof. The GitHub searches hit rate limits, and Zenodo, the Palomar registry and Semantic Scholar (citing papers) could not be opened, so a proof published there would have been missed. The argument is short and uses standard methods.

## References

* arXiv:2405.14635, as above.
* G. Kreweras, *Sur les partitions non croisées d'un cycle*, Discrete Math. 1 (1972) (the case d = 0, m = n; cited from memory, not consulted).
