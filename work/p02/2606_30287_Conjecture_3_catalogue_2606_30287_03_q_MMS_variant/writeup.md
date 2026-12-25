# Milojević–Sudakov, Conjecture 3 (nonnegative k-sums, n ≥ (3+ε)k): proof

**Source.** A. Milojević, B. Sudakov, *On the Probability a Weighted Bernoulli Sum Exceeds Its Mean*, arXiv:2606.30287v1, Conjecture 3.

**Statement.** For any constants ε, C > 0 and all sufficiently large integers n, k with n ≥ (3+ε)k: let x_1,…,x_n be reals with sum 0, at most C of them nonnegative, any two negative values equal. Then at least C(n−1,k−1) of the k-subsets S of [n] have nonnegative sum.

**Verdict.** True. The proof is complete and formalized in `solution.lean`. The repository checker printed PASS, id `own_arXiv_2606_30287_Conjecture_3_28e49c6c`; the only axioms are propext, Classical.choice and Quot.sound.

**What is borrowed and what is new.** Step 1 below, the inequality P[X > EX] ≥ p for 1/4 ≤ p < 1/3, is not ours. It comes from a Lean proof of Conjecture 1 credited to Ico-NLE (repository lefttosolve2/open-math-agents, pull request 259808, `proofs/arxiv-2606.30287.lean`, Apache 2.0). Our file contains an adapted copy, compiled and checked here, with several inequalities sharpened to strict ones. The transfer p → p/(1+p) also follows that file. The equality analysis (Step 2) and the passage to k-sets (Step 3) were done here.

Notation: v_i independent Bernoulli(p), q = 1−p, w_i ≥ 0, X = Σ w_i v_i, w(T) = Σ_{i∈T} w_i, Z = X − EX.

## Step 1 (Ico-NLE)
For 1/4 ≤ p < 1/3 and positive weights, P[X > EX] ≥ p. This is `strict_strip` in the Lean file: induction on the number of weights, with three cases for the largest weights a ≥ b ≥ c: b ≤ (1−2p)a ("dominant"); otherwise 2c ≤ b ("separated"); otherwise "comparable".

Two tools are used below.
- *Secant.* If w_i ≥ 0 and g(x+w_i) − g(x) ≤ w_i(q f(x) + p f(x+w_i)) for all i and x, then E[Z g(Z)] ≤ Var(Z) E f(Z).
- *Reflection.* For p ≤ 1/2 and every real a, E (a−Z)_+² ≤ E (a+Z)_+².

## Step 2. Equality analysis
**Theorem A.** Let 0 < p < 1/3, w ≥ 0, Σ w_i = 1, and w_i < 1−p for every i. Then P[X > p] > p.

(If w_i ≥ 1−p, the event is exactly {v_i = 1} and equality holds.)

*Upper strip, 1/4 ≤ p < 1/3.* Delete zero weights, so all weights are positive. Every outcome has positive probability, so a pointwise inequality used in Step 1 becomes strict on average once it is strict at one outcome. Let a be the largest weight. The hypothesis on a says: q·(sum of the others) > p·a.

1. *Dominant case.* Let Y be the centered sum of the other weights and S > 0 their total (S > 0 by the hypothesis). Conditioning on the coordinate of a,
   P[X>EX] − p = q P(Y > pa) − p P(Y ≤ −qa).
   - If S ≤ a, then Y ≥ −pS ≥ −pa > −qa, so the second term vanishes. The all-ones outcome gives Y = qS > pa, so the first is positive.
   - If S > a, Step 1 proves the difference is ≥ 0 from the pointwise bound
     q²p[(z−pa)_+² − (−z−pa)_+²] ≤ (1−2p) z·t(z), where
     t(z) = q[p(z−pa)_+ + q(z−qa)_+] + p(−z−2pqa)_+.
     This bound is strict at z < −pa except at z = −qa: the slack is q²p(−z−pa)² when −z ≤ 2pqa and p³(−z−qa)² when −z ≥ 2pqa. It is also strict at z > qa. The all-zeros outcome gives z = −pS < −pa, so we are done unless pS = qa. If pS = qa, the all-ones outcome gives z = qS > qa.
2. *Two weights, b > (1−2p)a.* The outcomes {a}, {b}, {a,b} all exceed the mean ({b} by hypothesis), so the probability is 1−q² > p.
3. *Separated case.* Let Y be the centered sum of the weights other than a and b, with total S. Put s = p(a+b)−b and v = a−p(a+b). Then
   P[X>EX] − p = (a term that is ≥ 0) + pq[P(Y>s) − P(Y≤−v)],
   and the hypothesis on a reads qS > s. Put u = max(s+qb/2, 0) and d = v − qb/2; one checks d > 0, d ≥ 2u and u < v.
   - If pS ≤ u, then Y ≥ −u > −v always, and the all-ones outcome has Y = qS > s, so the bracket is positive.
   - If pS > u, the pointwise bound (y−u)_+² − (−y−u)_+² ≤ y[(y−u)_+ + (−y−d)_+] used in Step 1 is strict at the all-zeros outcome y = −pS. With t = −y > u, the slack is (t−u)² if t ≤ d and t(d−2u)+u² if t ≥ d, which is positive since d > 0.
4. *Comparable case.* Here equality never occurs. After the three leading weights, the inequality of Step 1 is integrated from a pointwise bound, and that bound is strict at the all-zeros outcome of the remaining weights, in both variance ranges (Lean lemmas `high_neg` and `low_neg`). If no weights remain, the excess is evaluated directly and is positive because b+c exceeds the mean (`lead_zero`).

*Lower p.* Suppose Theorem A holds for some p < 1/2 and let r = p/(1+p), so (1−r)p = r. Let w_i < 1−r for all i.
- If some w_i ≥ 1−p, then w_i > r and 1−w_i > r. So {v_i = 1} lies in the event, and so does the outcome "all but i", giving probability > r.
- Otherwise sample a set R with rate r, and then a set R' with rate p from the complement of R. Since (1−r)p = r, R' is an r-random set. If w(R) ≤ r, the remaining total is s ≥ 1−r, and w(R') > ps ≥ r holds with conditional probability at least p. For R = ∅ this probability is at least P_p[X > p] > p. Hence, with P = P_r[X > r], P > p(1−P), that is P > r.

Every p in (0,1/3) has the form 1/(a+j) with 3 < a ≤ 4 and j ≥ 0 an integer. Starting from 1/a in [1/4,1/3) and iterating j times gives Theorem A for p. ∎

## Step 3. Passage to k-sets
Fix ε and C, put M = ⌊C⌋, and suppose the conjecture fails for them. Then there are counterexamples (n_t, k_t, x^t) with k_t → ∞ and n_t ≥ (3+ε)k_t.

*Weights.* For n > M there is a negative entry; let −a be the common negative value. Choose a set P of exactly M indices containing all nonnegative entries, and put w_i = (x_i+a)/(na). Then w ≥ 0, w = 0 off P, and Σ w_i = 1. For |S| = k, the sum of x over S is nonnegative exactly when w(S∩P) ≥ k/n. So the number of good k-sets is

N = Σ over T ⊆ P with w(T) ≥ k/n of C(n−M, k−|T|).

*One large weight.* If w_j ≥ k/n for some j, all k-sets containing j are good, which already gives C(n−1,k−1) of them. So in a counterexample every w_j < k/n.

*Limit.* The pairs (k_t/n_t, w^t) lie in a compact set. Pass to a subsequence converging to (p, w). Then Σ w_j = 1, 0 ≤ w_j ≤ p and p ≤ 1/(3+ε) < 1/3. Also p > 0, because 1 = Σ w_j ≤ Mp. Since w_j ≤ p < 1−p, Theorem A gives P_p[w(T) > p] > p.

For fixed c ≤ M, C(n_t−M, k_t−c)/C(n_t,k_t) → p^c(1−p)^{M−c}. If w(T) > p, then w^t(T) ≥ k_t/n_t for large t, and there are finitely many T. Therefore

liminf N_t / C(n_t,k_t) ≥ P_p[w(T) > p] > p = lim k_t/n_t = lim C(n_t−1,k_t−1)/C(n_t,k_t).

So N_t > C(n_t−1,k_t−1) for large t, contradicting the choice of counterexamples. ∎

The proof is by compactness and gives no explicit bound for "sufficiently large".

## Correction to the brief
The scout's sketch used d/dp μ_p(F) = 1 at the limit, which needs the event F to be realizable for p on both sides of p0. That can fail when some T has w(T) = p0 exactly. The argument above uses Theorem A instead and needs neither the derivative nor arXiv:2612.12625.

## Numerical checks (`check.py`, exact rational arithmetic)
- Theorem A: 22761 pairs (w,p) with integer weight shapes, up to 6 weights, including every p below 1/3 equal to a subset sum: no violation.
- Conjecture 3 for up to 5 nonnegative entries (weight shapes 1..5), k in {6,10,20,40,80} and eight values of n from 3k+1 to 5k+2: no failure.

These are sanity checks only; the proof does not depend on them.

## What remains uncertain
- Mathematically, nothing known: the Lean kernel checks the whole chain. The remaining question is whether the Lean `Statement` says what the paper says; it was compared clause by clause.
- Novelty: no earlier proof of Conjecture 3 below n = (4−δ)k was found. GitHub search was rate limited for part of the queries. Zenodo, Palomar and Semantic Scholar could not be opened.

## References
1. A. Milojević, B. Sudakov, arXiv:2606.30287 (read in full).
2. *Counting nonnegative k-sums: The Manickam–Miklós–Singhi conjecture and beyond*, arXiv:2612.12625 (introduction and selected statements read): Theorem 1.2, n ≥ (4−δ)k for large k.
3. Ico-NLE, Lean proof of Conjecture 1, github.com/lefttosolve2/open-math-agents, pull request 259808.
4. A. Pokrovskiy, *A linear bound on the Manickam–Miklós–Singhi conjecture*, JCTA 133 (2015) (cited through [1]).
