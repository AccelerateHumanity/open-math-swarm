# Conjecture 7.2 of arXiv:2610.17267: proof

**Priority note (added after the search below).** NOT TO BE PRESENTED AS FIRST. An earlier manuscript addresses this same conjecture: Shunpei Shimizu, 'A factor-four lower bound for the Frobenius problem with relatively prime multipliers (Jaffe's Conjecture 7.2)', draft v0.1.1, doi:10.5281/zenodo.23480212. Known to us only through citations in the-omega-institute/trureturing (Library/ArithUnits/jaffe2026denominators.md, issue 20244); zenodo.org is blocked on this machine, so the manuscript was not read and its completeness is not known to us. The same repository has a preregistration for Conjecture 7.2 (issue 16796), seen only as a search extract.

**Source.** G. N. Jaffe, *Denominators in the Farey Sequence, the Stern Sequence, and the Frobenius Problem with Relatively Prime Multipliers*, arXiv:2610.17267, Conjecture 7.2.

**Definitions (paper, Section 3).** Take coprime positive integers a, b. g(a,b) is the largest integer that cannot be written as n = ax + by with x, y non-negative, relatively prime integers. The paper sets g = ∞ if there is no largest such integer, so g = sup(ℤ \ S). Note that gcd(x,0) = x, so (1,0) and (0,1) are allowed. The Frobenius number is f(a,b) = ab - a - b.

**Conjecture 7.2.** For all relatively prime a, b ≥ 2, g(a,b) ≥ 4 f(a,b).

The set is a set of integers, so g ≥ 4f is equivalent to this: some non-representable integer n satisfies n ≥ 4f(a,b).

**Verdict: proved.** The proof is formalized in Lean and was accepted by the checker (`solution.lean`, id `own_arXiv_2610_17267_Conjecture_7_2_745e0185`).

## Key lemma (the shape of all solutions)

Let gcd(a,b) = 1, m ≥ 1, 0 ≤ u < b and 0 ≤ v < a. Put

  n = (m-1)ab + au + bv.

Then the non-negative solutions of ax + by = n are exactly the m points

  P_k = (u + kb, v + (m-1-k)a),  k = 0, …, m-1.

*Proof.* Reducing mod b gives ax ≡ au, so x ≡ u (mod b). Since 0 ≤ u < b, this means x = u + kb with k ≥ 0. Substituting and dividing by b gives ak + y = (m-1)a + v. Because v < a, this forces k ≤ m-1 and y = v + (m-1-k)a. Conversely, every P_k is a solution. ∎

So n is non-representable as soon as every P_k has gcd(x_k, y_k) ≠ 1. We prove this by giving, for each k, a common divisor d_k ≥ 2 of both coordinates of P_k.

**Bound.** When m ≥ 5 we get n ≥ 4ab > 4f automatically. When m = 4 and v ≥ a-4 we get n ≥ 3ab + b(a-4) ≥ 4ab - 4a - 4b.

## Case analysis

By symmetry (swap x and y) we may assume a < b; a = b is impossible.

1. **a = 2.** Here b ≥ 3 is odd. Take m = 2, u = b-1, v = 0, so n = 4b-2 ≥ 4b-8 = 4f.
   - P_0 = (b-1, 2) is divisible by 2.
   - P_1 = (2b-1, 0) has gcd 2b-1 > 1.

   This is the paper's value g(2,b) = 4b-2.

2. **a ≥ 15 and b ≥ 25.** Take m = 5, u = 24b mod 30 (so u ≤ 24 < b) and v = 2a mod 30 (so v < a because a ≥ 15). Modulo 30, P_k ≡ ((24+k)b, (6-k)a). For k = 0, 1, 2, 3, 4 the common divisors are 2, 5, 2, 3, 2.

3. **3 ≤ a ≤ 14 and b ≥ L_a.** Use one family per a, with u = c·b mod L_a (so u < L_a ≤ b). For each k the prime p_k divides the number y_k = v + (m-1-k)a, and c + k ≡ 0 (mod p_k), so p_k also divides x_k = u + kb ≡ (c+k)b.

   | a | m | v | p_0..p_{m-1} | c | L_a |
   |---|---|---|---|---|---|
   | 3 | 4 | 2 | 11,2,5,2 | 33 | 110 |
   | 4 | 4 | 2 | 7,2,3,2 | 7 | 42 |
   | 5 | 5 | 0 | 2,3,2,5,2 | 2 | 30 |
   | 6 | 4 | 4 | 11,2,5,2 | 33 | 110 |
   | 7 | 5 | 0 | 2,3,2,7,2 | 32 | 42 |
   | 8 | 4 | 4 | 7,2,3,2 | 7 | 42 |
   | 9 | 4 | 6 | 3,2,5,2 | 3 | 30 |
   | 10 | 5 | 0 | 2,3,2,5,2 | 2 | 30 |
   | 11 | 5 | 0 | 2,3,2,11,2 | 8 | 66 |
   | 12 | 5 | 6 | 2,7,2,3,2 | 6 | 42 |
   | 13 | 4 | 9 | 2,5,2,3 | 24 | 30 |
   | 14 | 4 | 12 | 2,5,2,3 | 24 | 30 |

   Every m = 4 row has v ≥ a-4, so the bound holds in every row.

4. **Finite remainder.** This covers 3 ≤ a ≤ 14 with a < b < L_a, and 15 ≤ a < b ≤ 24: 325 coprime pairs in total. For each pair a computer search found an explicit witness (m, u, v) with n ≥ 4f and gcd(P_k) ≠ 1 for all k. These witnesses are listed in `solution.lean`, and each one is checked there by `decide`.

## Verification

- `verify.py N BR` runs the case rule for all coprime 2 ≤ a < b < N. For each pair it checks that the witness satisfies gcd(P_k) ≠ 1 and n ≥ 4f. For a, b < BR it also checks non-representability by brute force over all solutions. It was run with N = 300, BR = 120 and with N = 1000: no failures.
- `families.py` holds the family data. `gen_lean.py` generates `solution.lean` from `header.lean`, `footer.lean` and the finite witnesses.
- **Lean.** `solution.lean` defines `Statement` and was accepted (PASS). The axioms used are only propext, Classical.choice and Quot.sound.

## Formalization of the statement

`NonRep a b = {n : ℤ | ¬∃ x y : ℕ, Coprime x y ∧ n = a x + b y}` and `frob a b = ab - a - b` in ℤ. `Statement` says: for all a, b ≥ 2 coprime, (∃ n ∈ NonRep a b with 4·frob ≤ n) ∧ (every greatest element g of NonRep a b satisfies 4·frob ≤ g). The first conjunct is exactly g(a,b) ≥ 4f(a,b) for g = sup(ℤ \ S) with values in ℤ ∪ {∞}, which is the paper's convention. We do not prove that g is finite; the paper proves that (Theorem 4.3), and the conjecture does not need it.

## Remarks

- The proof actually gives more. For a, b ≥ 15 with max(a,b) ≥ 25, and in every m = 5 family, it gives g(a,b) ≥ 4ab.
- **Prior art.** Our lookup (prior.py: GitHub and trackers) and a web search found nothing beyond the paper. PR lefttosolve2/open-math-agents#97761 only formalizes Proposition 5.2 (g(2,b) = 4b-2), as a statement with `sorry`. Zenodo, Semantic Scholar and the Palomar registry could not be reached from this machine.
