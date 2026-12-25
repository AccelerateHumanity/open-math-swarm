# Conjecture 4.6 of arXiv:2310.02499 (M. Ren): already disproved elsewhere; a second, shorter proof

**Verdict: already solved (disproved).** Priority belongs to the Open Math Agents repository
(github.com/lefttosolve2/open-math-agents): `proofs/ren-forest-tail-reduction.lean`, author "Apkallu Works",
merged 24 Dec 2026 as PR #347767 (commit fea733cd1). The formal statement there is by cenyejinxi (PR #346637,
23 Dec 2026); the problem was proposed by JJYYY-JJY (PR #248808), whose commit of 10 Dec 2026 is titled
"Refute Ren's forest tail-reduction conjecture" (that commit contains only the proposal, no proof; the PR
discussion could not be opened). Their counterexample is the same, S = {132, 312}. We read their statement,
the outline and the end of the proof; the file contains no `sorry`, axiom or `native_decide`. We did not
compile it or check it line by line.

The proof below was found and checked in Lean before we opened that file. It uses a different argument.
It is not a first solution.

## Statement
f_n(S) = number of rooted labeled (unordered) forests on [n] avoiding S; L_S = lim f_n(S)^(1/n)/n. For a covered
set S = {pi_1,...,pi_m} (some pattern begins with its smallest, some with its largest element; the pattern 1 is
excluded), let S_i be S with pi_i replaced by the pattern of pi_i(2)...pi_i(k). Conjecture: L_S = max_i L_{S_i}.
The paper itself says it may fail for S = {132, 312}.

## Theorem
Let S = {132, 312}, so S_1 = {21, 312}, S_2 = {132, 12}. For all n,
f_n(S_1), f_n(S_2) <= n!  and  f_n(S) >= (1/8) c^n n!,  c = (11/10)^(1/9) > 1.
Hence liminf f_n(S)^(1/n)/n >= c/e > 1/e >= L_{S_i}: the conjecture fails whether or not L_S exists.

## Proof
*Upper bound.* Avoiding 21 (resp. 12) makes every label larger (resp. smaller) than its parent's; there are n!
such forests.

*Class.* Call a forest nice if no label lies strictly between the labels of two of its ancestors. Nice forests
avoid 132 and 312. Call a leaf good if its label exceeds the labels of all its ancestors. Let N(n,a) be the number
of nice forests on [n] with at least a good leaves.

*Step: N(n+1, a-1) >= (n+1+a) N(n,a) for a >= 1.* Shift the labels up by one and insert a new label 1 either
(i) as a leaf below any vertex or as an isolated root (n+1 ways), or (ii) between a good leaf w and its parent, or
above w if w is a root (at least a ways). The label 1 is never strictly between two labels. In (i) it has no
descendants. In (ii) its only descendant is w, which exceeds all its ancestors, old and new. So the result is nice.
In (i) at most one good leaf (the new parent) is lost; in (ii) none is. Contracting 1 recovers the old forest; 1 is
a leaf in (i) and not in (ii); its parent, respectively its child, recovers the choice. So the insertion is injective.

*Iteration.* N(n+i, a-i) >= (n+1+a)^i N(n,a) for i <= a, since (n+i)+1+(a-i) is constant.

*Base: N(n,a) >= n!/4 if 4a <= n.* Increasing forests are nice and all their leaves are good. Label j is a leaf in
prod_{i<=j} i * prod_{i>j} (i-1) = n! j/n of the n! increasing forests, so they have (n+1)/2 leaves on average.
If P is the proportion with at least a leaves then (n+1)/2 <= nP + a, so P >= 1/4.

*Conclusion.* Write n = 9m+r, 0 <= r <= 8. Start from 8m+r vertices with a = 2m and insert m minima:
f_n(S) >= (10m+r+1)^m (8m+r)!/4, while n! <= (8m+r)! (9m+r)^m and 10(10m+r+1) >= 11(9m+r). So
f_n(S) >= (11/10)^m n!/4 >= (1/8) c^n n!, because c^r <= 2. QED

## Checks
- `solution.lean`: complete Lean proof of the negation, accepted by the project checker as
  own_arXiv_2310_02499_Conjecture_4_6_97226c05 (axioms propext, Classical.choice, Quot.sound). There `Statement`
  asserts that the limits exist and that L_S is the maximum, as the printed equation does; `exponential_gap` gives
  the version that does not need existence.
- `check.py`: brute force for n <= 6 gives f_n(S) = 1, 3, 14, 87, 671, 6163 and f_n(S_i) = n!, and confirms the
  insertion step (nice, injective, at most one good leaf lost) and the average number of leaves.

## What remains open
Existence and value of L_{132,312}. The scout's floating-point estimate, about 0.488, is not proved here.

## Sources not reached
Zenodo, Palomar, Semantic Scholar; most GitHub API searches were rate limited. Web searches gave extracts only.

## References
- M. Ren, Stanley-Wilf Limits for Patterns in Rooted Labeled Forests, arXiv:2310.02499 (read in full text extract, main sections).
- Open Math Agents, PRs #248808, #346637, #347767.
