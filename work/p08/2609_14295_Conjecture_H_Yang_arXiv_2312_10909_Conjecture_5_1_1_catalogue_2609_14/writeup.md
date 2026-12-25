# Yang's Laguerre thresholds for differences of p(n) and p̄(n): six table entries are too small

**Source.** E. Y. Y. Yang, *Laguerre inequalities and determinantal inequalities for the finite difference of the partition functions*, arXiv:2312.10909v1, Conjecture 5.1 (1), with Tables 1 and 2 (read in the PDF). Restated as Conjecture H in *The Jensen–Pólya program and inequalities for arithmetic sequences*, arXiv:2609.14295v2.

**Statement.** Let Δf(n) = f(n+1) − f(n) and
L_m(a)(n) = ½ Σ_{j=0}^{2m} (−1)^{j+m} C(2m,j) a(n+j) a(n+2m−j).
For 1 ≤ m ≤ 11 and 1 ≤ k ≤ 5: L_m(Δ^k p)(n) ≥ 0 for all n ≥ L_p(k,m), and L_m(Δ^k p̄)(n) ≥ 0 for all n ≥ L_p̄(k,m), with the 110 thresholds printed in Tables 1 and 2.

**Verdict.** False as printed, both for p and for p̄. Six of the 110 thresholds are too small. The disproof is formalized (`solution.lean`, checker id `own_arXiv_2312_10909_Conjecture_5_1_1_d6027fbc`; axioms propext, Classical.choice, Quot.sound).

**What this does and does not mean.** The failure is in individual table entries, not in the phenomenon. Some of the wrong entries look like slips in making the table: 1767 and 2346 repeat other entries of Table 1, and 3785 may be 3875 with two digits exchanged. With the six entries corrected as below, no violation was found for n + m ≤ 22000. That corrected conjecture remains open; nothing here proves it. The asymptotic theorem 1.12 of arXiv:2609.14295 is not affected.

## Counterexamples

| sequence | k | m | printed threshold | last failure found | failures at or after the printed threshold | corrected threshold (numerical) |
|---|---|---|---|---|---|---|
| p | 3 | 4 | 1767 | 2162 | 198 | 2163 |
| p | 4 | 5 | 2346 | 3898 | 777 | 3899 |
| p̄ | 1 | 9 | 2146 | 2151 | 2 (2148, 2151) | 2152 |
| p̄ | 2 | 8 | 1859 | 1860 | 1 | 1861 |
| p̄ | 2 | 11 | 3785 | 3873 | 30 | 3874 |
| p̄ | 3 | 6 | 1126 | 1129 | 2 (1126, 1129) | 1130 |

For example L_6(Δ³p̄)(1129) = −4914644161609398731120403765417372020330994678288960, while L_p̄(3,6) = 1126.

"Last failure" and "corrected threshold" come from an exact integer search over n + m ≤ 22000 (`thresholds.py`, output `thresholds_results.txt`), not from a proof for all n. Each counterexample itself is one exact evaluation. `verify.py` recomputes them with p and p̄ obtained from the Euler products, not from the recurrences used in the search.

**Convention.** For k = 1 the search gives exactly Yang's printed value as the least threshold for all m for p, and for all m except 1 and 9 for p̄ (at m = 1 the printed 7 is valid but not least). So the forward convention is the one used for k = 1, and the failure for p̄, k = 1, m = 9 does not depend on a reading of the definition. For k ≥ 2 the other printed values are valid, usually k − 1 larger than the least threshold; the exceptions are p̄ with (k,m) = (4,4), where the printed value is the least one, and the six wrong entries.

**Backward differences.** arXiv:2609.14295 writes a(n) − a(n−1). The k-th backward difference at n + k equals the k-th forward difference at n, so every failure moves up by k and all six remain counterexamples to Conjecture H. The Lean file also proves this version false (`not_statementBackward`).

## The Lean proof

Partitions are Mathlib's `Nat.Partition`; an overpartition is a partition with a chosen subset of its distinct part sizes; Δ is Mathlib's `fwdDiff 1`; the tables are copied in full.

1. Let P, O be the generating functions of p, p̄, and E = ∏(1 − q^i). From the product formula for partition generating functions, P·E = 1 and O·E² = E(q²), since (1 + 2y/(1−y))(1−y)² = 1 − y² for y = q^i.
2. Mathlib's pentagonal number theorem gives E = Σ(−1)^k q^{k(3k−1)/2}. Truncate modulo q^N and put q = x = 2^B. With T = Σ_{i<N} p(i)x^i and e the integer value of the truncated pentagonal sum, T·e ≡ 1 (mod x^N). For p̄, T·e² ≡ e(x²).
3. e is odd, so T is determined modulo x^N by an integer D satisfying the same congruence. D is computed by Newton iteration and its congruence is checked by the Lean kernel.
4. p(i) ≤ 2^i and p̄(i) ≤ 4^i, so for B ≥ N (resp. B ≥ 2N) the values are the base-x digits of T, and hence of D.
5. The required 2m + k + 1 consecutive values are read off, and the sign of L_m is an integer computation.

`table_entries_fail` states all six failures; `solution : ¬ Statement` uses L_9(Δp̄)(2151) < 0.

## Prior art and gaps

- Web searches found no counterexample, correction or proof of these thresholds. No published version of arXiv:2312.10909 was found, so a journal version with corrected tables cannot be excluded.
- Zenodo, Semantic Scholar and the Palomar registry could not be opened from this machine. The shared GitHub search quota was used up: a search for 2609.14295 returned nothing, but searches for 2312.10909 and for the content words were never answered.
- The thresholds of Tables 3–5 (determinants, third-order Turán, invariant I) are not treated here.

## References

- arXiv:2312.10909, E. Y. Y. Yang.
- arXiv:2609.14295, Conjecture H and Theorem 1.12.
- The six failures were first found by an earlier search in this project; its count "202" for p, k = 3, m = 4 started at n = 1760, and the correct number from 1767 on is 198.
