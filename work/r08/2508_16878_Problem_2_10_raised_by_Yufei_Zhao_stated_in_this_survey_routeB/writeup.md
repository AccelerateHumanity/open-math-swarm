# Problem 2.10 of "Polynomial Property Testing" (arXiv:2508.16878), raised by Yufei Zhao

**Verdict: already solved (affirmatively).** Xiaohui Bei and Wenhao Wu, *The Optimizer's Windfall: Bounding
Hindsight Gain under Random Restrictions*, arXiv:2611.03468v1 (2 Nov 2026): Theorem 5, Theorem 11,
Corollary 6.1 ("Zhao's question") and Remark 6.4. It is a preprint; we know of no peer review. We make no novelty claim.

## Statement
"Prove or disprove: for every eps > 0 there is M = M(eps) > 0 such that the following holds. Let G be an n-vertex
graph with e(G) >= M n, and let S be a random subset of V(G) including each element independently with probability 1/2.
Then with high probability |maxcut(G[S])/e(G[S]) - maxcut(G)/e(G)| <= eps."

According to Bei-Wu (citing the 2019 Oberwolfach report, which we did not open), Zhao's original question is whether the
fraction is preserved for every sequence G_N with e(G_N)/v(G_N) -> infinity.

What "with high probability" means matters:

* **Failure probability -> 0 as e(G)/n -> infinity** (equivalently: for all eps, eta there is M(eps, eta) with failure
  probability <= eta). TRUE: Bei-Wu, with error O(sqrt(log rho / rho)) and failure probability <= 4 rho^-3, rho = e(G)/n.
* **M depends on eps only, and failure probability -> 0 as n -> infinity with M fixed.** FALSE, for an easy reason.
  Example: K independent hubs joined completely to t disjoint cliques of size 2K. Then e(G)/n -> (4K-1)/2, and for K even
  the max-cut density of G is at least 9/16 (hubs on one side, K/2 vertices of each clique with them). With probability
  2^-K, whatever t is, S contains no hub; then as t -> infinity the density of G[S] tends to (K+1)/(2K), close to 1/2.
  Route C uses the simpler example K_{k,m} plus a disjoint triangle. This refutes only this literal reading;
  it does not contradict Bei-Wu and does not answer Zhao's question negatively.

Correction to the brief: the double-sampling argument in the survey needs roughly e(G) >> n^{7/4}
(error n^{-1/4} at density e/n^2). It does not cover every density n^{1+c}.

## Independent check of the key estimate
We found the argument below before opening the Bei-Wu paper. It has the same structure as their proof
(comparison at an optimal point, then Rademacher contraction), and supports their result for p = 1/2.

**Claim.** For G with n vertices and m edges, 0 <= E mc(G[S]) - mc(G)/4 <= (3/16) sqrt(2mn).

Proof. The lower bound follows by restricting an optimal cut. For the upper bound discard isolated vertices, let A be the
adjacency matrix, d the degrees, s the indicator of S, xi = 2s-1 (independent signs), sigma a +-1 vector optimal for G[S]
extended by any signs, and g = (s_v sigma_v).

1. Let tau minimise Q(tau) = sum_u (A(g - tau/2))_u^2 / d_u over [-1,1]^V. Put q = g - tau/2, p_u = (Aq)_u/d_u, c = Ap.
   Since dQ/dtau_v = -c_v, optimality gives c.tau = sum_v |c_v|. Hence
   Q = p.Aq = c.q = sum c_v s_v sigma_v - (1/2) sum |c_v| <= (1/2) sum_v xi_v |c_v|.
2. As Q = sum d_u p_u^2, Q = 2Q - Q <= sup_p [ sum_v xi_v |(Ap)_v| - sum_u d_u p_u^2 ]. By Ledoux-Talagrand contraction
   (t -> |t| is 1-Lipschitz, with the deterministic offset kept) the expected sup is at most
   E sup_p [ sum_u p_u (A xi)_u - sum_u d_u p_u^2 ] <= E sum_u (A xi)_u^2/(4 d_u) <= n/4. So E Q <= n/4.
3. With r = g + tau/2, |r_u| <= 3/2 and g.Ag - tau.A tau/4 = q.Ar = sum_u r_u d_u p_u, of absolute value at most
   (3/2) sqrt(2m) sqrt(Q), whose mean is at most (3/4) sqrt(2mn).
4. g.Ag = 2e(G[S]) - 4mc(G[S]). The form tau.A tau is multilinear (zero diagonal), so on the cube it is at least
   2m - 4mc(G). Taking means, with E e(G[S]) = m/4, gives the claim. QED

**Conclusion.** Changing the membership of v changes mc(G[S]) and e(G[S]) by at most d_v, so by Efron-Stein both have
variance at most (1/4) sum d_v^2 <= mn/2. Relative to m the bias and the standard deviations are O(sqrt(n/m)), so for every
eps, eta there is M(eps, eta) with failure probability at most eta.

## Verification
`check.py` computes E mc(G[S]) exactly for 153 graphs on 3 to 9 vertices; all satisfy the claim
(largest ratio gap/bound 0.175). It also prints densities for the hub example.

## What was and was not checked
We read Sections 3 and 6 of arXiv:2611.03468 (Lemma 3.1, Lemma 3.2, Theorem 8, Theorem 11, Corollary 6.1, Remark 6.4) and
found no error in the parts used for p = 1/2; we did not check the rest line by line. No Lean proof was attempted here, since
the question was already settled. Zenodo, Semantic Scholar and the Palomar registry could not be opened, and several GitHub
searches hit rate limits.

## References
* L. Gishboliner, A. Shapira, Polynomial Property Testing, arXiv:2508.16878, Problem 2.10.
* X. Bei, W. Wu, The Optimizer's Windfall, arXiv:2611.03468.
