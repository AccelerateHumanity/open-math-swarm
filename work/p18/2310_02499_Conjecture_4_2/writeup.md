# Conjecture 4.2 of arXiv:2310.02499 (forest Stanley-Wilf limit 1 forces S empty)

**Source.** M. Ren, *Stanley-Wilf Limits for Patterns in Rooted Labeled Forests*, arXiv:2310.02499v1, Section 4.1, Conjecture 4.2: "If L_S = 1, then S = ∅."

**Verdict.** True. Complete proof below; formalized in `solution.lean`, accepted by the project checker as `own_arXiv_2310_02499_Conjecture_4_2_9ddd7151` (axioms: propext, Classical.choice, Quot.sound).

## Statement
A rooted labeled forest on [n] is a forest with vertex set [n] and one distinguished root in each component. It contains a pattern π (a permutation of [k]) if there are vertices v_1,…,v_k, each v_i a proper ancestor of v_{i+1}, with labels in the relative order of π. It avoids S if it contains no π in S; f_n(S) counts the forests on [n] avoiding S, and L_S = lim f_n(S)^{1/n}/n.

**Theorem.** For every k ≥ 1 and every pattern π of length k there are C ≥ 0 and 0 < c < 1, depending only on π (in fact only on k), such that f_n(S) ≤ C c^{⌊n/k⌋} (n+1)^n for all S containing π and all n ≥ k. Hence limsup f_n(S)^{1/n}/n ≤ c^{1/k} < 1 for every nonempty S, and L_S = 1 implies S = ∅.

No assumption that S is finite or uncovered, or that L_S exists, is needed for the limsup bound. The paper ignores the pattern 1; allowing it (or the empty pattern) changes nothing, since then f_n(S) = 0 for n ≥ 1.

## Proof
**1. Parent functions.** Send a forest F to p : [n] → [n] ∪ {∗}, where p(v) is the parent of v and p(root) = ∗. This map is injective. We count among all (n+1)^n functions p, acyclic or not. Since ((n+1)^n)^{1/n}/n → 1, nothing is lost on the exponential scale, and the values p(v) of a uniformly random p are independent and uniform. Write N = n+1.

**2. Layers.** Let m = ⌊n/k⌋ ≥ 1, and for i = 1,…,k let B_i be the π(i)-th block of m consecutive labels: B_i = {(π(i)−1)m+1, …, π(i)m}. These are disjoint, of size m. Put A_1 = B_1 and A_{i+1} = {v ∈ B_{i+1} : p(v) ∈ A_i}. If A_k ≠ ∅, there are u_i ∈ B_i with p(u_{i+1}) = u_i, and by the choice of blocks u_1,…,u_k are ordered like π. So if p comes from a forest F, then F contains π. Hence f_n(S) ≤ #{p : A_k = ∅}.

**3. Claim.** For each j ≤ k there are L_j ≥ 1, C_j ≥ 0 and c_j < 1, depending only on j and k, with #{p : L_j |A_j| ≤ m} ≤ C_j c_j^m N^n.

*j = 1.* |A_1| = m ≥ 1, so L_1 = 2, C_1 = 0 works.

*j → j+1.* Let K = 2k, so that N ≤ Km (because n < km + k). Functions with L_j|A_j| ≤ m are counted by induction. For the others, |A_j|/N ≥ 1/(L_j K). The set A_j depends only on the values of p on B_2 ∪ … ∪ B_j, which is disjoint from B_{j+1}. Fix p outside B_{j+1}; then A = A_j is fixed, and giving weight 1/2 to each v ∈ B_{j+1} with p(v) ∈ A,

  Σ 2^{−|A_{j+1}|} = (N − |A|/2)^m ≤ (ρN)^m, where ρ = 1 − 1/(2 L_j K) ∈ [1/2, 1),

the sum being over the values of p on B_{j+1}. Let t = (1 + 1/ρ)/2 > 1, so tρ = (1+ρ)/2 < 1, and choose an integer M with t^M > 2. If (M+1)|A_{j+1}| ≤ m, then 2^{|A_{j+1}|} ≤ t^{M|A_{j+1}|} ≤ t^m. So the number of these functions with (M+1)|A_{j+1}| ≤ m is at most t^m ρ^m N^n. Take L_{j+1} = M+1, C_{j+1} = C_j + 1, c_{j+1} = max(c_j, tρ).

**4. Conclusion.** A_k = ∅ implies L_k|A_k| = 0 ≤ m, so f_n(S) ≤ C_k c_k^{⌊n/k⌋}(n+1)^n. Taking n-th roots and dividing by n gives limsup ≤ c_k^{1/k} < 1. ∎

**Remark (not formalized).** The chain in step 2 consists of successive parents, so it is a *consecutive* instance of π. The same argument therefore bounds the number of forests consecutively avoiding S.

## Checks
- `check.py` enumerates all forests for n ≤ 6. It confirms the count (n+1)^{n−1}, f_n(12) = f_n(21) = n!, and the inclusion of step 2 (every avoiding forest has A_k = ∅) for all patterns of length 2 and 3.
- Lean: `RootedForest` is an acyclic `SimpleGraph (Fin n)` with a root set meeting every component exactly once; ancestors are defined through the path from the root; `Statement` says that if f_n(S)^{1/n}/n tends to 1 then S = ∅, for every set S of permutations. `forestCount_le` is the theorem's quantitative bound for n ≥ k.

## Limits of the result
The constant c is not optimized. The argument gives no algorithm for convergent upper bounds (Question 4.1) and says nothing about Conjecture 4.3.

## Prior art
No earlier settlement of Conjecture 4.2 was found by GitHub search, by the project's tracker copies, or by web search (extracts only). Some GitHub queries were refused by rate limits. arXiv:2007.12690v2 and 2005.08889v2 were searched by keyword only. Zenodo, the Palomar registry and Semantic Scholar could not be opened. The one related item found, pull request 248808 in lefttosolve2/open-math-agents, has a commit titled as a refutation of the tail-reduction conjecture, which is Conjecture 4.6 of the same paper, a different statement; its proposal file was read, not its proof.

## Correction (December 25, 2026): not first

ProbXiv record of 17 August 2026, a machine-written proof (GPT-5.5) that nobody has reviewed: https://probxiv.com/problems/stanley-wilf-limits-for-patterns-in-rooted-labeled-forests-3

Our work was found independently and is checked in Lean, but it is not the first.

## References
- M. Ren, arXiv:2310.02499; M. Ren, arXiv:2007.12690; S. Garg and A. Peng, arXiv:2005.08889.
