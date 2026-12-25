# Problem 2.10 of "Polynomial Property Testing" (Gishboliner–Shapira, arXiv:2508.16878), raised by Yufei Zhao — Route A

## Statement (survey, p. 10)
For every eps > 0 there is M = M(eps) > 0 such that: if G is an n-vertex graph with e(G) >= M n and S includes each
vertex independently with probability 1/2, then with high probability
|maxcut(G[S])/e(G[S]) - maxcut(G)/e(G)| <= eps.

## Verdict: already solved (intended meaning), literal fixed-M reading trivially false

**Intended question (Zhao, Oberwolfach 2019): is the max-cut fraction preserved w.h.p. whenever e(G_N)/v(G_N) -> infinity?**
Answered affirmatively by X. Bei and W. Wu, *The Optimizer's Windfall: Bounding Hindsight Gain under Random Restrictions*,
arXiv:2611.03468v1 (Nov 2026), Theorem 5 / Corollary 6.1 ("Zhao's question"): if p_N rho_N -> infinity, rho_N = e/v, then
with probability -> 1, G_N[S] has an edge and the max-cut fractions differ by at most C (p_N rho_N)^{-1/4}. Remark 6.4 gives,
at p = 1/2, error O(sqrt(log rho / rho)) with failure probability <= 4 rho^{-3}. So for every eps, eta there is M(eps, eta)
with failure probability <= eta. I read the statements of Theorem 5, Corollary 6.1, Proposition 6.2 and Remark 6.4 in the
local arXiv copy; I did not check the proofs line by line. Route B (sibling folder) found the same reference first and
gives an independent proof sketch of the key bias bound.

**Literal reading (M = M(eps) only, failure probability -> 0 as n -> infinity): false, for a reason clearly not intended.**
Counterexample: k = ceil(M)+1 hubs joined to all of L leaves, plus a disjoint triangle (n = L+k+3).
Then e(G) >= kL >= M n for L >= (k+3)^2, and maxcut(G) >= e(G) - 3, so the density of G is >= 11/12 once e(G) >= 36.
With probability >= 2^{-(k+3)} (independent of n), S contains no hub and all three triangle vertices; then G[S] is a
triangle plus isolated vertices, density 2/3. The deviation exceeds 1/5 with probability bounded away from 0 as n -> infinity.
This failure probability decays like 2^{-M}, so it does not contradict Bei–Wu.

This is formalized and compiles without sorry in `solution.lean` (theorem `Swarm.solution : ¬ Statement`, where Statement
is the literal reading, counting a sample as bad only if G[S] has an edge). I did not submit it to the checker, because
publishing it under the problem's label as a "disproof" would misrepresent the status of Zhao's question, which is
answered positively.

## Sources not opened
Zenodo, Semantic Scholar, Palomar registry (blocked); the Oberwolfach 2019 report.

## References
- L. Gishboliner, A. Shapira, Polynomial Property Testing, arXiv:2508.16878, Problem 2.10.
- X. Bei, W. Wu, The Optimizer's Windfall: Bounding Hindsight Gain under Random Restrictions, arXiv:2611.03468v1,
  Theorem 5, Corollary 6.1, Proposition 6.2, Remark 6.4.
