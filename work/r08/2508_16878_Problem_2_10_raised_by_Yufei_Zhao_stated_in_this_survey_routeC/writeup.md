# arXiv:2508.16878, Problem 2.10 (raised by Yufei Zhao): what "with high probability" can mean

## Source
Polynomial Property Testing (survey), arXiv:2508.16878, Problem 2.10, page 10. I read the text through cloud/paper.py.

## Statement as printed
For every ε > 0 there is M = M(ε) > 0 such that the following holds. Let G be an n-vertex graph with e(G) ≥ M·n. Let S be a random subset of V(G) that contains each vertex independently with probability 1/2. Then with high probability
|maxcut(G[S])/e(G[S]) − maxcut(G)/e(G)| ≤ ε.

The survey notes two things: a disjoint union of triangles shows the hypothesis e(G) ≫ n is needed, and Theorem 2.9 (Alon–de la Vega–Kannan–Karpinski) settles the case e(G) ≥ n^{1.8}.

## Verdict: ill-posed as printed
"With high probability" has a standard meaning: the probability tends to 1 as n → ∞, with ε and M fixed. Under that reading the statement is **false**, for a trivial reason the authors surely did not intend. If a bounded number of vertices carry almost all the edges, the event that S misses all of them has probability bounded away from 0, however large n is.

### Counterexample
Fix any M > 0. Put k = ⌈M⌉ + 1 and m large. Let G be the disjoint union of K_{k,m} and a triangle K_3, so n = k + m + 3.
* The k hubs are joined to the m leaves, which gives e(G) ≥ km. This is at least M·n once m ≥ ⌈M⌉(k+3) (because km ≥ Mm + m ≥ Mm + M(k+3)).
* Take as one side the hubs together with one triangle vertex. Every edge is cut except one triangle edge, so maxcut(G) ≥ e(G) − 1. Hence maxcut(G)/e(G) ≥ 11/12 once e(G) ≥ 12.
* Suppose S contains no hub and all three triangle vertices. Then G[S] is a triangle plus isolated vertices, and maxcut(G[S])/e(G[S]) = 2/3. This happens with probability exactly 2^{-(k+3)}, which does not depend on m: there are 2^m such sets among the 2^{k+m+3} subsets.
* On that event the difference is at least 11/12 − 2/3 = 1/4 > 1/5.

Take ε = 1/5 and any M. Along this family, as n → ∞, the failure probability stays at least 2^{-(⌈M⌉+4)} > 0, so it does not tend to 0.

### Lean
`solution.lean` defines e(H), cut sizes, maxcut(H), the density maxcut/e (with 0/0 = 0), and the induced subgraph through Mathlib's `SimpleGraph.induce`. It states the problem as:

∀ ε>0 ∃ M>0 ∀ δ>0 ∃ N, for every finite vertex type V with |V| ≥ N and every graph G with M·|V| ≤ e(G),
#{S ⊆ V : ε < |dens(G[S]) − dens(G)|} / 2^{|V|} ≤ δ.

Here the uniform measure on subsets is exactly the model "each vertex independently with probability 1/2". The file proves `¬ Statement`. The checker accepted it in disproof mode: PASS, id `own_arXiv_2508_16878_Problem_2_10_fb32dad6`, axioms propext, Classical.choice, Quot.sound.

## What remains open (the intended problem)
The sensible version lets the failure probability depend on M:

> For all ε, δ > 0 there is M = M(ε, δ) such that every G with e(G) ≥ M·n satisfies P(|…| > ε) ≤ δ.

Equivalently, the failure probability tends to 0 as M → ∞, uniformly in n. This version is **not** settled here. The counterexample only shows that M(ε, δ) must grow at least like log₂(1/δ): failure has probability at least 2^{-(M+O(1))}. So no version with a failure probability that is o(1) as n → ∞ for fixed M can hold. I did not obtain a proof or disproof of the corrected version.

## Prior art check
* cloud/prior.py: no relevant hit.
* GitHub searches through prior.py were partly rate-limited.
* Zenodo, Semantic Scholar and Palomar are blocked on this machine and were not searched.
* No web search was done by this agent. The brief reports one earlier web search that found nothing.
