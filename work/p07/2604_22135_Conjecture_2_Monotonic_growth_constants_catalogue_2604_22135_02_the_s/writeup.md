# Strict growth of the constants for 132-avoiding permutations with bounded jumps

**Source.** N. Nadler, *On 132-Avoiding Permutations with an Adjacency Constraint*, arXiv:2604.22135v1, Conjecture 2.

**Statement.** Let A_n^(m) be the number of permutations π of length n that avoid 132 and satisfy |π_{i+1} − π_i| ≤ m for all i.
For fixed m ≥ 1 the limit α_m = lim (A_n^(m))^{1/n} exists, 1 = α_1 < α_2 < α_3 < ⋯ < 4, and α_m → 4.

**Verdict.** True, and already proved earlier by others, see "What was known". Proof below; the whole conjecture is also proved in Lean 4 (`solution.lean`, checker id `own_arXiv_2604_22135_Conjecture_2_f616f99f`).

**What was known.** Mayama and Akita (arXiv:2605.23519, Theorems 4.12 and 4.14) proved that α_m exists, α_m ≤ α_{m+1}, α_m < 4 and α_m → 4.
**Already settled (found after this proof was finished).** The strict inequality α_m < α_{m+1}, and with it all of Conjecture 2, was proved before by A. C. Li, Strict Growth and Descent Thresholds for Bounded-Gap 132-Avoiders, https://doi.org/10.5281/zenodo.22648521 (first public version 8 September 2026 according to its README), Lean 4 formalization: https://github.com/crabsatellite/bounded-gap-growth. Its theorem `paperUnweighted_adjacent_growth_strict` states the strict inequality for the same permutations; we read the statement and the README but did not rebuild that project, and Zenodo could not be opened here. **Credit for settling the conjecture belongs to that paper (strictness) and to Mayama and Akita (the rest).** The proof here was found independently and is a second proof. The proof below is self-contained and reproves the known parts in a different way.

## 1. A recursion

For a nonempty 132-avoider σ of length s let p = s − (first entry) and q = s − (last entry), the *depths* of its ends.
Write the maximum of a 132-avoider as L n R; all of L lies above all of R.

Every permutation in the class is built in exactly one way from the one-element permutation by two kinds of steps:

- *append*: σ → σ n (the case R empty). Allowed iff q + 1 ≤ m. New depths (p + 1, 0).
- *block of size i + 1*: σ → L n σ with |L| = i ≥ 0. Allowed iff i + 1 + p ≤ m. New depths (d(L), q + i + 1), where d(L) = 0 for empty L, and otherwise d(L) = 1 + depth of the first entry of L.

In a block |L| ≤ m − 1, so L can be any 132-avoider of length i and its own constraints are automatic. Also d(L) ≤ i.

Let E(p,q;k) = E_m(p,q;k) be the number of step sequences from depths (p,q) that add exactly k entries. Then E(p,q;0) = 1,

E(p,q;k+1) = [q < m] E(p+1,0;k) + Σ_{i ≤ k, i+p < m} Σ_{|L| = i} E(d(L), q+i+1; k−i),   (1)

and **A_{n+1}^(m) = E_m(0,0;n)**. By induction on k:

- E is nonincreasing in p and in q, and does not depend on q once q ≥ m;
- E_m ≤ E_{m+1};
- E(p,q;k) ≤ 1 if p ≥ m (only appends remain);
- E(0,q;k) ≥ 1.

## 2. The limit exists

For m = 1, (1) gives 1 ≤ E(0,0;k) ≤ 2, so α_1 = 1.

Let m ≥ 2, write e(k) = E(0,0;k) and S(k) = max(E(0,1;k), E(1,0;k)).
A one-element block leads from (1,0) to (0,1) and an append leads from (0,1) to (1,0), so S is nondecreasing. Both states are reached from (0,0) in one step, so S(k) ≤ e(k+1).
By (1) and monotonicity in the depths, e(k+1) ≤ C S(k) with C = 1 + Σ_{i<m} Cat(i). Hence

e(k) ≤ C e(k') for k ≤ k'.   (2)

Let Win(p,q;n) = Σ_{0 ≤ j < m, j ≤ n} E(p,q;n−j). Summing (1),

Win(p,q;n+1) = [n+1 < m] + [q < m] Win(p+1,0;n) + Σ_{i ≤ n, i+p < m} Σ_{|L|=i} Win(d(L), q+i+1; n−i).

*Claim.* E(p,q;n+k) ≤ C² e(k) Win(p,q;n).

Use strong induction on n. For n = 0, Win = 1 and E(p,q;k) ≤ e(k). For the step, expand E(p,q;n+1+k) by (1).
The append and the blocks with i ≤ n are bounded by induction. A block with i > n exists only if n + 1 < m; it contributes at most e(n+k−i) ≤ C e(k) by (2), and there are at most C such blocks in total. So they contribute at most C² e(k)·[n+1 < m].

By (2), Win(0,0;n) ≤ m C e(n). So e(n+k) ≤ m C³ e(n) e(k), and Fekete's lemma applied to log(m C³ e(n)) gives the limit.

## 3. Strict increase

Fix m ≥ 1 and put M = m + 1. For 0 < x ≤ 1 let H(p,q) = Σ_k E_M(p,q;k) x^k in [0,∞]. From (1),

H(p,q) = 1 + [q < M] x H(p+1,0) + Σ_{i+p < M} x^{i+1} Σ_{|L|=i} H(d(L), q+i+1).   (3)

Put δ = x^{M+1}.

**Lemma A.** If d + 1 < M and Q ≥ 1, then (1+δ) H(d+1,Q) ≤ H(d,Q).

*Proof, case Q < M.*
For e < M we have H(e,0) ≥ H(e+1,0) + x^{M−e} H(0,1).
For e = M−1 a one-element block is allowed from depth M−1 and not from depth M; it contributes x H(0,1).
For smaller e use the append term in (3): the gain at e+1 is multiplied by x, and the block terms are at least as large.
Applying the append term once more, now from (d,Q) with Q < M, gives H(d,Q) ≥ H(d+1,Q) + x^{M−d} H(0,1). Finally H(0,1) ≥ H(d+1,Q) because Q ≥ 1.

*Case Q ≥ M.*
From depth d the blocks with i = M−1−d are allowed, and from d+1 they are not. For each i there is an L of length i with d(L) ≤ 1 (empty, or with its maximum first).
So H(d,Q) ≥ H(d+1,Q) + x^{M−d} H(1,Q') with Q' ≥ M.
Since M ≥ 2, a one-element block gives H(1,Q') ≥ x H(0,Q'+1), and H(0,Q'+1) = H(0,Q) ≥ H(d+1,Q) because the second argument is irrelevant from M on. ∎

**Lemma B.** If 1 ≤ P < M, then (1+δ) H(P,1) ≤ H(P,0).

*Proof.*
From last depth M−1 an append is allowed and from M it is not, so H(0,M−1) ≥ H(0,M) + x H(1,0).
Going down through one-element blocks, H(0,e) ≥ H(0,e+1) + x^{M−e} H(1,0) for e < M.
Take e = 1 and use one more one-element block, from (P,0): H(P,0) ≥ H(P,1) + x^M H(1,0). Finally H(1,0) ≥ H(P,1). ∎

**Proposition.** Let 0 < x ≤ 1 and 0 ≤ y ≤ 1 satisfy y^{i+1} ≤ (1+δ) x^{i+1} for 0 ≤ i < m. Then for all p < m, all q and all k,

E_m(p,q;k) y^k ≤ H(p+1,q+1).

*Proof.* Strong induction on k. For k = 0 the right side is at least 1. For k + 1 compare (1) for m with (3) for M at (p+1,q+1), term by term. The allowed blocks are the same, i + p < m, and appending is allowed in both or in neither.

- *Blocks.* By induction the term is at most y^{i+1} H(d(L)+1, Q) with Q = q+i+2 ≥ 1 and d(L) ≤ i ≤ m−1. By Lemma A this is at most x^{i+1} H(d(L),Q), the corresponding term of (3).
- *Append, p + 1 < m.* The term is at most y H(p+2,1) ≤ x H(p+2,0) by Lemma B.
- *Append, p + 1 = m.* Then E_m(m,0;k) ≤ 1 and y^{k+1} ≤ 1, so the term is at most the summand 1 in (3). ∎

**Conclusion.** First, α_2 > 1. For m = 2 and q ≥ 2, starting either with a one-element block, or with the block of size 2 (L = (1)) followed by a one-element block, gives E(0,q;k+3) ≥ E(0,q+1;k+2) + E(0,q+3;k). Two more one-element blocks bound the first summand below by E(0,q+3;k), and the second argument is irrelevant from 2 on, so E(0,q;k+3) ≥ 2 E(0,q;k). Hence E_2(0,0;3j) ≥ E_2(0,2;3j) ≥ 2^j.
By monotonicity in m, α' := α_{m+1} > 1 for all m ≥ 1.

Let a = 1/α' < 1. Choose ε in (0,1) with (1+ε)^m ≤ 1 + (a/2)^{m+2} and a(1+ε) ≤ 1.
Then choose x < a with x > a/2 and x > a/(1+ε), and put y = x(1+ε). So a < y ≤ 1.
The hypotheses of the Proposition hold, and H(1,1) ≤ H(0,0) < ∞ because x < 1/α'.
So E_m(0,0;k) y^k is bounded, and α_m ≤ 1/y < 1/a = α_{m+1}. ∎

## 4. The bound 4 and the limit

A_n^(m) ≤ Cat(n) ≤ 4^n gives α_m ≤ 4 for all m, and then α_m < α_{m+1} ≤ 4.

If m ≥ 2(k+1), all blocks of size k+1 can follow each other freely, since d(L) + k + 1 ≤ 2k+1 ≤ m. So E_m(0,0;(k+1)j) ≥ Cat(k)^j and α_m ≥ Cat(k)^{1/(k+1)}. This tends to 4 as k → ∞ because 4^k ≤ 2(k+1)² Cat(k). Hence α_m → 4. ∎

## Checks

- **Lean 4.** `solution.lean` states the conjecture for `Equiv.Perm (Fin n)` and proves all of it. The checker printed PASS, and the proof uses only the axioms propext, Classical.choice and Quot.sound.
- **Numerics.** `check.py` (`python3 check.py`) compares recursion (1) with brute force for m ≤ 7, n ≤ 8. It tests the inequalities of Lemmas A and B on truncated series for m ≤ 5.
  It also estimates the constants from the ratio of the terms k = 399, 400: 1.8265 (m = 3), 2.1024, 2.3516, 2.5358, 2.6751 (m = 7). For m = 2 the 400th root gives 1.468; the exact value is 1.4656.

## Remaining uncertainty

The mathematics is formally checked. The open point is priority: searches of arXiv extracts, GitHub and the local copies of public trackers on 25 December 2026 found no earlier proof of strictness.

- Zenodo, the Palomar registry and Semantic Scholar could not be opened.
- The Left to Solve proof files opened for this paper (pull requests 55648, 170498, 172937) prove only the position restriction for the maximum.
- The Lean files of the-omega-institute/trureturing on this paper concern the finite-state count, not growth constants.

## References

1. N. Nadler, *On 132-Avoiding Permutations with an Adjacency Constraint*, arXiv:2604.22135.
2. Mayama and Akita, *Finite-state enumeration of adjacency-constrained 132-avoiding permutations*, arXiv:2605.23519.
