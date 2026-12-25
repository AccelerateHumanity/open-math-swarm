# arXiv:2604.11922, Conjecture 5.2 (p-Stam validity for p <= 2), with Conjecture 5.1

## Source and statement
Source: B. Hashemi, "Spectral Structure in Finite Free Information Inequalities and p-Stam Phase Transitions", arXiv:2604.11922v2, Conjecture 5.2 (and Conjecture 5.1, the phase transition at p* = 2).

For p > 1 and a monic real-rooted f of degree n with roots a_1..a_n, the paper sets Phi_{n,p}(f) = sum_i |sum_{j != i} 1/(a_i - a_j)|^p. This is the unnormalised form (6), and it is +infinity when a root is repeated. Conjecture 5.2 says that for all n >= 3, all p in (1,2] and all monic real-rooted f, g of degree n,
  Phi_{n,p}(f [+]_n g)^{-1/(p-1)} >= Phi_{n,p}(f)^{-1/(p-1)} + Phi_{n,p}(g)^{-1/(p-1)}.   (7)
The brief states this correctly. p = 2 is Theorem 1.4 of Garza-Vargas, Srivastava and Stier (arXiv:2602.15822). The paper proves that (7) fails at the Hermite pair for every p > 2 (Proposition 5.5), so Conjecture 5.2 implies Conjecture 5.1.

## Verdict: no progress
I did not settle the conjecture.

## Prior art (as of 2026-12-25)
- cloud/prior.py: the only hits for 2604.11922 concern Conjecture 4.1, the spectrum of E_n (Open Math Agents issue 182830 and PRs 46233, 50675, 225212). The 'finite free Stam' hits are p = 2 formalisations only (atlas-lean, terminal-bench-science). Some GitHub queries were refused by the rate limit.
- Web search, two phrasings: no proof or counterexample for 1 < p < 2.
- Not searched (blocked here): Zenodo, the Palomar registry, Semantic Scholar.

## What I checked (standard facts, not a new partial result)
Let c be the roots of f [+] g, and let A = dc/da and B = dc/db (GVSS Lemma 3.4). These matrices are doubly stochastic. Lemma 3.2 gives (x+y) s(c) = x A s(a) + y B s(b) for all real x, y. Proposition 5.3 gives ||Au + Bv||_2 <= ||(u,v)||_2 for mean-zero u and v.

1. **Reduction (Blachman/Hoelder).** Fix (n,p). Suppose ||Au + Bv||_p^p <= ||u||_p^p + ||v||_p^p for all mean-zero u, v. Then (7) holds for that (n,p).
   Proof: put u = lam s(a) and v = (1-lam) s(b). This gives ||s(c)||_p^p <= lam^p P^p + (1-lam)^p Q^p, where P = ||s(a)||_p and Q = ||s(b)||_p. The minimum over lam of the right side is (P^{-q} + Q^{-q})^{1-p}, with q = p/(p-1). That is exactly (7).
   The dual form in the brief, E_q(A^T u) + E_q(B^T u) <= E_q(u), is equivalent to this by duality on l^p modulo constants. The paper already notes that the sign of the deficit is governed by the l^p contraction ratio of the coupling.
2. **Weak inequality.** s(c) = A s(a) and doubly stochastic matrices contract every l^p norm, so Phi_p(f [+] g) <= min(Phi_p(f), Phi_p(g)) for all p >= 1.
3. **Heat-flow monotonicity.** Under the heat flow, a' = s(a) and s' = -L s, where L is the graph Laplacian with weights w_ij = (a_i - a_j)^{-2}. Then
   d/dt sum_i |s_i|^p = -p sum_{i<j} w_ij (phi(s_i) - phi(s_j))(s_i - s_j) <= 0, with phi(x) = |x|^{p-2} x.
   Consequence: when one input is negligible, the first-order deficit is positive for every p > 1. This matches the numerics, where the deficit tends to 0 only in that degenerate regime.

## Obstacle
At p = 1 the map J(u,v) = Au + Bv is a contraction of l^1 + l^1 on all of R^n + R^n. At p = 2 it is a contraction on the mean-zero subspace V only. The orthogonal projection onto V has l^1 norm 2(1 - 1/n), so Riesz-Thorin applied to J composed with that projection gives only a constant bigger than 1.

I tested the "abstract" version numerically, with any doubly stochastic A, B satisfying AA^T + BB^T <= I on the complement of 1, and found no violation in about 1000 random trials before I stopped the run; the largest ratio was 0.979, at n = 4 and p = 1.9 (script abstract_test.py, Nelder-Mead, n = 3..5). This is evidence only.

## Uncertain / not done
- No proof and no counterexample for 1 < p < 2.
- No Lean formalisation.
