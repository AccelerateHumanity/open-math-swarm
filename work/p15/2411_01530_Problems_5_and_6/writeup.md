# Antiregular graphs maximise sum |d(u)-d(v)|^c for every 0 < c < 1

**Source.** M. Knor, R. Skrekovski, S. Filipovski, D. Dimitrov, *Extremizing antiregular graphs by modifying total sigma-irregularity*, arXiv:2411.01530 (Appl. Math. Comput. 490 (2025)), Problems 5 and 6.

**Setting.** For a simple graph G on n vertices and p > 0, sigma_t^p(G) is the sum of |d(u)-d(v)|^p over unordered pairs of vertices. A graph is antiregular if it has exactly n-1 distinct degrees; for each n >= 2 there are two such graphs, one connected and one its complement. The paper takes n >= 4.

- Problem 5: for f(n) = 1/n, is the maximum of sigma_t^{f(n)} achieved by an antiregular graph?
- Problem 6: the same for f(n) = c, a constant in (0,1).

**Verdict.** Yes to both. The Lean 4 file `solution.lean` proves this (checker id `own_arXiv_2411_01530_Problems_5_and_6_a2444137`).

**Theorem.** Let n >= 2 and let phi be a nondecreasing concave function on {0,...,n} with phi(0) = 0. Put I(G) = sum over pairs of phi(|d(u)-d(v)|). Then I(G) <= I(A) for every graph G and every antiregular graph A on n vertices. If phi is strictly concave, equality holds only when G is antiregular.

With phi(k) = k^c this settles Problem 6 (c in (0,1)) and Problem 5 (c = 1/n), with uniqueness up to complement. For c = 1 it gives the maximality part only.

## Proof

Let lambda(m) = phi(m) - phi(m-1) for m >= 1. By hypothesis lambda >= 0 and lambda is nonincreasing.

**Step 1 (tangent line).** For all integers k >= 0, m >= 1:
phi(k) <= phi(m) + lambda(m)(k-m), with equality for k = m-1 and k = m. (Sum the increments.) If lambda is strictly decreasing, equality holds only for these two k.

**Step 2 (antiregular degrees).** Let a_1 >= ... >= a_n be the degrees of an antiregular graph. Then a_i - a_j is j-i-1 or j-i for all i < j. Indeed degrees 0 and n-1 cannot both occur, so the n-1 distinct values are {1,...,n-1} or {0,...,n-2}. These are n-1 consecutive integers taken by n terms, so all consecutive differences are 1 except one, which is 0.

**Step 3 (degree lemma).** If P, Q are disjoint sets of k vertices of a graph on n vertices, then
sum_P d - sum_Q d <= k(n-k-1).
Each v in P has at most n-k-1 neighbours outside Q, so sum_P d <= k(n-k-1) + e(P,Q), and sum_Q d >= e(P,Q).

**Step 4 (comparison).** Let d_1 >= ... >= d_n be the degrees of G. For i < j apply Step 1 with m = j-i and k = d_i-d_j. By Step 2, a_i-a_j is m-1 or m, so phi(a_i-a_j) lies on the same line. Hence
phi(d_i-d_j) - phi(a_i-a_j) <= lambda(j-i) [ (d_i-d_j) - (a_i-a_j) ].
Summing over i < j and grouping by m = j-i:

I(G) - I(A) <= sum_{m=1}^{n-1} lambda(m) [ S_m(d) - S_m(a) ],  where S_m(x) = sum_{i=1}^{n-m} (x_i - x_{i+m}).

S_m(x) is the sum of the n-m largest terms minus the sum of the n-m smallest. After cancelling the common terms it is the sum of the k largest minus the sum of the k smallest, with k = min(m, n-m) <= n/2.

- By Step 3, S_m(d) <= k(n-k-1).
- By Step 2, S_m(a) = sum_{i=1}^{k} (a_i - a_{n+1-i}) >= sum_{i=1}^{k} (n-2i) = k(n-k-1).

(If n = 2k and i = k, the pair is (k, k+1) and the bound reads a_k - a_{k+1} >= 0.) Since lambda(m) >= 0, I(G) <= I(A).

**Step 5 (uniqueness).** Suppose phi is strictly concave and I(G) = I(A). Then every inequality of Step 4 is an equality, so by Step 1 d_i - d_j is j-i-1 or j-i for all i < j. Consecutive differences are therefore 0 or 1, and d_1 - d_n >= n-2. Also d_1 - d_n <= n-2, because degrees 0 and n-1 cannot coexist. So exactly one consecutive difference is 0, there are n-1 distinct degrees, and G is antiregular. QED

## Checks

- `solution.lean` was accepted by the checker with only the axioms propext, Classical.choice and Quot.sound. It states Problems 5 and 6 for all n >= 4: antiregular graphs exist, and every one of them attains the maximum over all graphs on n vertices. The uniqueness statement (Step 5) and the general phi are proved here on paper only, not in Lean.
- `check.py` runs over all graphic sequences (isolated vertices allowed) for n = 2,...,9 and nine exponents, in floating point. It tests the sorted form of Step 3, the linear majorant of Step 4, and that the maximisers are exactly the two antiregular sequences. No failure.

## Relation to other results, and what was not checked

- The paper proves the case f(n) <= log_{n-2}((n-1)/(n-2)) and reports a computer check of f = 1/n for n <= 11.
- Conjectures 10 and 11 of the paper concern graphs of maximum degree at most 4 and are not addressed here. According to its search extract, Dimitrov, Filipovski, Knor, Skrekovski, *Modified Total Sigma-Irregularity in Chemical Graphs*, Discrete Math. Lett. 18 (2026) 1-7, disproves Conjecture 11. That is no contradiction: the antiregular graph has maximum degree n-1 or n-2.
- No earlier solution of Problems 5 and 6 was found, but the search was incomplete. The full text of the Discrete Math. Lett. paper and the abstract of a 2026 conference talk by M. Knor (CSGT 2026), whose search extract mentions which exponents make antiregular graphs extremal, could not be opened. Zenodo, Semantic Scholar and the Palomar registry were also unreachable. The novelty of the result is therefore not certain; its correctness does not depend on this.
