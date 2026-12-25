# arXiv:2606.20311, Conjecture 6.8 (pqr case): a counterexample

**Source.** E. Fiore, G. D. Nasr, C. Stone, *Dice Relabeling Using Square-Sided Dice*, arXiv:2606.20311v1 (June 2026), Section 6, Definition 6.1, Corollary 6.3, Proposition 6.4, Table 2, Theorem 6.5, Lemma 6.6 and Conjecture 6.8.

## Setting (from the paper)
Let p, q, r be distinct primes and let φ_n be the n-th cyclotomic polynomial. For a, b, c, d in {0,1,2}:

- A_{abcd}(x) = x φ_p² φ_q² φ_{pq}^a φ_{pr}^b φ_{qr}^c φ_{pqr}^d
- B_{abcd}(x) = x φ_r² φ_{pq}^a φ_{pr}^b φ_{qr}^c φ_{pqr}^d

The paper pairs A_{abcd} with B_{2-a,2-b,2-c,2-d}. The product of the pair is (x(1-x^{pqr})/(1-x))², the generating function of two standard pqr-sided dice.

- **Corollary 6.3** excludes a vector when a+b+c > 4+d (A has a negative coefficient) or when (2-a)+(2-b)+(2-c) > 2+(2-d) (B has a negative coefficient). Proposition 6.4 says this covers 36 vectors, and I confirmed the count is 36.
- **Table 2** prints 12 rows: 2000, 2101, 2011, 2111, 2112, 2202, 2212, 2112 (printed a second time), 2022, 2122, 2222, and 1111. The last row carries the condition max(p,q,r) = r, min(p,q,r) = 2. Because of the duplicate, the table holds only 11 distinct vectors.
- **Conjecture 6.8 (verbatim):** "In the remaining 33 pairs of the polynomials A_{abcd} and B_{2−a,2−b,2−c,2−d} (including the case where p ≠ 2 for when a = b = c = d = 1), one of the two polynomials will have a negative coefficient."

Read literally, 81 − 36 − 11 = 34 vectors remain, not 33. The paper's "33" equals 81 − 36 − 12, so it counts the duplicate row twice.

## Verdict: the conjecture is false
**Counterexample:** (a,b,c,d) = (2,2,1,1) with (p,q,r) = (2,3,7).

- (2,2,1,1) is not excluded by Corollary 6.3, since a+b+c = 5 ≤ 4+d = 5 and 0+0+1 = 1 ≤ 2+1 = 3.
- (2,2,1,1) is not a row of Table 2.

The two polynomials are:

- A_{2211} = x φ_2² φ_3² φ_6² φ_14² φ_21 φ_42 = x (1+x²+x⁴)(1+x⁷)(1+x⁷+x¹⁴)(1+x²¹).

  This follows from φ_2φ_14 = 1+x⁷, φ_2φ_6φ_14φ_42 = 1+x²¹, φ_3φ_21 = 1+x⁷+x¹⁴ and φ_3φ_6 = 1+x²+x⁴. All of its coefficients are in {0,1,2}, and A(1) = 36.
- B_{0011} = x φ_7² φ_21 φ_42 = x(1 + 2x + 2x² + 2x³ + 2x⁴ + 2x⁵ + 3x⁶ + 2x⁷ + x¹² + 2x¹⁵ + 2x¹⁶ + 2x¹⁷ + 3x¹⁸ + 2x¹⁹ + 2x²⁰ + 2x²¹ + x²⁴ + 2x²⁹ + 3x³⁰ + 2x³¹ + 2x³² + 2x³³ + 2x³⁴ + 2x³⁵ + x³⁶). All of its coefficients are nonnegative, and B(1) = 49.

Here 36 = (pq)² and 49 = r². The product A·B equals (x(1+x+…+x⁴¹))². So the pair is a 36-sided die and a 49-sided die, both with nonnegative labels, and together they have the same sum distribution as two standard 42-sided dice.

**The counterexample survives the ambiguity in the vector set.** The duplicated row could be a misprint for some other vector, and one might worry that this vector is 2211 itself. The symmetric vector 2121 at (p,q,r) = (3,2,7) gives literally the same two polynomials, because swapping p and q exchanges b and c. The paper requires only that the primes are distinct, so 2121 at (3,2,7) is also a counterexample. Neither 2211 nor 2121 is in Table 2, and a single misprinted row cannot account for both. So the conjecture fails under the literal reading (34 vectors) and also under any reading in which the duplicate stands for one other vector.

## Verification
- `check.py` (sympy) expands both pairs. It confirms that every coefficient is nonnegative, that A(1) = 36 and B(1) = 49, and that A·B = x²(1+…+x⁴¹)².
- **Lean 4 / Mathlib (accepted by the checker: PASS, id `own_arXiv_2606_20311_Conjecture_6_8_d0e8087f`, mode disproof; axioms used: propext, Classical.choice, Quot.sound), file `solution.lean`.**
  - `Statement` quantifies over all distinct primes p, q, r and all a, b, c, d ≤ 2 such that ¬Cor63 and (a,b,c,d) ∉ table2. Here table2 is the 12 printed rows. The conclusion is that A_{abcd} or B_{2-a,2-b,2-c,2-d} has a coefficient < 0.
  - The parenthetical case "1111 with p ≠ 2" is left out. This weakens `Statement`, so `¬Statement` is the stronger claim.
  - The proof computes φ_6, φ_14, φ_21 and φ_42 from Mathlib's `cyclotomic_expand_eq_cyclotomic_mul` by cancelling a nonzero factor. It then writes A and B as images of explicit ℕ[X] polynomials, using `ring`. Images of ℕ[X] polynomials have nonnegative coefficients.

## What remains open / uncertain
- The scout's scan (primes < 32, pqr ≤ 9000) reported a pattern. Apart from Table 2, the only extra vector was 2211, and it occurred exactly for p = 2 and r ≡ 1 mod q (and for 2121 under the swap of p and q). This scan is not my work, and I neither re-ran nor proved this classification. A proof for the family p = 2, r ≡ 1 mod q is open. For p = 2, B_{0011} = x φ_r(x)² φ_{qr}(x²), and A_{2211} factors much as in the example above.
- I did not check the paper's other claims, for example Theorem 6.5 for its first 11 rows.

## Prior art
- `prior.py` found no settlement on Open Math Agents, the trackers or GitHub repositories.
- The GitHub issues search succeeded on the second run for "dice relabeling cyclotomic". Its only hit is a lean4human repository on Question 1.2 (same-size relabelings), which is a different question. The other GitHub issues searches ran out of quota.
- Web searches found only the paper and its 2024 predecessor (Chao, Gabel, Larson, Nasr, arXiv:2408.10331).
- I could not search Zenodo, the Palomar registry or Semantic Scholar, because these hosts are blocked here.
