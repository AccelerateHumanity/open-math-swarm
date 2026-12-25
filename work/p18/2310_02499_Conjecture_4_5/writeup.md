# Conjecture 4.5 of arXiv:2310.02499 is false: f_n(S) = O(t_{n+1}(S)) for a covered set S

**Source.** M. Ren, *Stanley-Wilf Limits for Patterns in Rooted Labeled Forests*, arXiv:2310.02499v1, Section 4.1, Conjecture 4.5: "A set S of patterns is uncovered if and only if it satisfies f_n = O(t_{n+1})."

**Verdict.** False. Counterexample: S = {132, 213, 231, 312, 321}, all patterns of length 3 except 123. The disproof is checked in Lean (`solution.lean`, id `own_arXiv_2310_02499_Conjecture_4_5_f775ddd9`; axioms propext, Classical.choice, Quot.sound).

## Statement
A rooted labeled forest on [n] has vertex set [n] and one distinguished root in each component; children are unordered. It contains a pattern π (a permutation of [k]) if there are vertices v_1,…,v_k, each v_i a proper ancestor of v_{i+1}, with labels in the relative order of π. f_n(S) and t_n(S) count the rooted forests, resp. rooted trees, on [n] that contain no pattern of S. S is *covered* if some pattern of S begins with its smallest element and some pattern of S begins with its largest element (Definition 3.1); otherwise it is *uncovered*. The pattern 1 is excluded.

For uncovered S the paper proves f_n ≤ t_{n+1}. That direction stands. The converse fails.

**Theorem.** Let S = {132, 213, 231, 312, 321}. S is covered (132 begins with 1, 312 with 3), and no pattern of S contains another. For all n,

  n! ≤ t_{n+1}(S) and f_n(S) ≤ e^6 n!, so f_n(S) ≤ e^6 t_{n+1}(S).

More precisely, t_n(S) = 0! + 1! + … + (n−1)! for n ≥ 1, and f_n(S)/t_{n+1}(S) → exp(∫_0^1 (e^u − 1)/u du) = 3.7355….

**Why redundancy matters.** Read literally, the conjecture already fails for {21, 132}: this set is covered by the printed definition, but 132 contains 21, so it has the same avoiders as the uncovered set {21}, and f_n = t_{n+1} = n!. That is a defect of wording only. The set S above has no redundant pattern, so it also refutes the intended statement.

## Proof
*Structure.* A forest avoids S exactly when every chain u, v, w (each a proper ancestor of the next) has u < v < w. Let v be a child of u with v < u. If u had a parent w, the chain w, u, v would violate this; if v had a child w, so would u, v, w. So u is a root and v is a leaf.

*Trees.* Consequently a tree avoiding S with root u consists of
- all labels smaller than u, each a leaf attached to u, and
- the labels larger than u, each with a parent that is u or a smaller label larger than u.

(A label v < u other than u has a parent w. If w > v, then w is a root, so w = u. If w < v, then w < u; taking the least v < u whose parent is not u, w is a child of u, hence a leaf, a contradiction. A label v > u has a parent w < v, as w > v would force w = u; and w ≥ u because labels below u are leaves.) Conversely, every such tree avoids S. If j labels are larger than u, there are j! choices. Summing over the roots of trees on n labels, t_n(S) = 0! + … + (n−1)!. In particular t_{n+1}(S) ≥ n!.

*Forests.* Split off the component of one fixed label: with m = n − 1 remaining labels,

  f_{m+1} = Σ_k C(m,k) t_{k+1} f_{m−k}.

Put b_m = f_m/m! and ε_k = (0! + … + (k−1)!)/k!, so t_{k+1}/k! = 1 + ε_k. Then

  (m+1) b_{m+1} = Σ_{k≤m} (1 + ε_k) b_{m−k}.

Define e_0 = 1 and (m+1) e_{m+1} = Σ_{k≤m} ε_k e_{m−k}. By induction b_m = e_0 + … + e_m. (In generating functions, Σ b_m x^m = E(x)/(1−x) with E(x) = exp(R(x)), R(x) = Σ_k ε_k x^{k+1}/(k+1).)

*Bound.* ε_{k+1} = (1 + ε_k)/(k+1) gives ε_k ≤ 3/(k+1) by induction (the cases k ≤ 2 are ε = 0, 1, 1). So R(1) ≤ 3 Σ_{k≥1} 1/(k+1)² ≤ 6. All e_m are nonnegative, so b_M ≤ E(1) = e^{R(1)} ≤ e^6. ∎

*The limit.* b_m → E(1) = e^{R(1)}, and t_{n+1}/n! = 1 + ε_n → 1, so f_n/t_{n+1} → e^{R(1)}. With T the exponential generating function of t_n, R(x) = T(x) + log(1−x). From t_{k+1} = k! + t_k (k ≥ 0, t_0 = 0) we get T' = T + 1/(1−x), so T(x) = ∫_0^x e^w/(1−x+w) dw and R(x) = ∫_0^x (e^w − 1)/(1−x+w) dw → ∫_0^1 (e^w − 1)/w dw = 1.3179… as x → 1.

## What the example says about the paper's heuristic
The paper expects t_{n+1}/f_n, the mean number of admissible new root labels for a random avoiding forest, to tend to 0 for covered S. Here it tends to 0.2677…. With positive probability a random forest avoiding S is increasing, and then the label 1 can be added as a root although S contains 132.

## Lean
`Statement` is the literal conjecture for all sets S (finite or infinite) of patterns of length at least 2, with `Covered` as in Definition 3.1 and Mathlib's `=O[atTop]`. `solution : ¬ Statement`. The theorem `irredundant_counterexample` states that the set above is finite, irredundant and covered and satisfies f_n = O(t_{n+1}); `solution` is deduced from it. `forests_le_trees` is the bound f_n ≤ e^6 t_{n+1} for every n. The exact formula for t_n and the limit 3.7355… are proved only on paper.

## Checks
`check.py` enumerates all forests for n ≤ 7 from the definition of containment and finds (f_n, t_n) = (1,1), (3,2), (11,4), (51,10), (285,34), (1859,154), (13867,874), as the recursion predicts. The recursion gives f_n/t_{n+1} = 3.5770 (n = 50), 3.6584 (100), 3.6976 (200), 3.7167 (400).

## What remains open
Which covered sets satisfy f_n = O(t_{n+1}). It fails for {132, 231, 321} (shown in the paper) and, by computation only, seems to fail for {132, 312}.

## Prior art
No earlier settlement of Conjecture 4.5 was found, by the project's lookup (tracker copies, GitHub issues, pull requests and repositories naming the arXiv number) or by web search (extracts only). Several GitHub searches by wording were refused by rate limits. Pull request 248808 of lefttosolve2/open-math-agents concerns Conjecture 4.6 of the same paper. Zenodo, the Palomar registry, Semantic Scholar and lists of citing papers could not be opened.

## Correction (December 25, 2026): partly known before

The conjecture as printed was refuted in a ProbXiv record of 17 August 2026 (GPT-5.5): https://probxiv.com/problems/stanley-wilf-limits-for-patterns-in-rooted-labeled-forests-6 . We found no earlier counterexample for sets without redundant patterns, which our second example covers.

Only the remaining part is without an earlier source that we could find.

## References
- M. Ren, *Stanley-Wilf Limits for Patterns in Rooted Labeled Forests*, arXiv:2310.02499.
