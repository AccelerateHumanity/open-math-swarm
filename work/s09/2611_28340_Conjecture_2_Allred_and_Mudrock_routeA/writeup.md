# Allred-Mudrock conjecture on K_p v G: already solved (true); an independent short proof

**Source.** arXiv:2611.28340, Conjecture 2 = arXiv:2505.05662, Conjecture 6 (Allred, Mudrock).

**Statement.** For every finite nonempty simple graph G there is p >= 1 with P_l(K_p v G, m) = P(K_p v G, m) for all m >= 1.

## Verdict: already_solved. The conjecture is true, so there is no counterexample.

Priority: https://github.com/3956418278-dotcom/allred-mudrock-lean4 , commit e538606, 27 Nov 2026 (no personal name given): written proof with an explicit p, and a Lean 4 / Mathlib formalization (`allred_mudrock_join_conjecture`, `allred_mudrock_join_eq_inf`).
Found by the route B agent. Here the written proof was read (no gap found), the main Lean statements and definitions were compared with the conjecture (they match), and a keyword search found no sorry or axiom. That Lean code was not compiled here.

## Independent proof

It was worked out before that repository was seen and uses a different argument. Route B found essentially the same argument separately. No priority is claimed. `draft.lean` formalizes it completely: it compiles without sorry, and `#print axioms` gives propext, Classical.choice, Quot.sound. It was compiled in probe mode only and not submitted to the checker, since the result is not new.

Let n = |V(G)|, H_p = K_p v G, N = p + k, and r_p(k) = P_l(H_p, N)/P(H_p, N). If P(G,k) = 0 then P(H_p,N) = 0, and P(H_p,m) = 0 for m <= p; there is nothing to prove in these cases.

**1. Near-constant lists.** Let p >= 1, k >= 1, let L be an N-assignment of H_p, |A| = N, D = sum_v |A \ L(v)|. If (k+1)D <= N then P(H_p, L) >= P(H_p, N).
If D = 0, L is constant. Otherwise take v and b in L(v) \ A. In proper A-colourings each vertex takes each colour of A equally often, so at most a fraction D/N of them violate L. The same holds for the colourings with v -> b and the other vertices coloured from A; let R be their number. Every vertex sees a clique of size p = N - k, so P(H_p, N) <= kR. The two families are disjoint, hence P(H_p, L) >= (1 - D/N)(1 + 1/k) P(H_p, N) >= P(H_p, N).

**2. Recursion.** r_{p+1}(k) >= min(1, r_p(k)(1 + 1/((k+1)(p+k)))) for k >= 1.
Put M = p + k, and let A be the list (size M+1) of a K_{p+1}-vertex u, with D as above. If (k+1)D <= M+1 use step 1. Otherwise colour u with c in A. The other lists have size M, or M+1 at the vertices missing c; averaging over the deletion of a colour gives a factor 1+1/M for each such vertex. Summing over c gives the factor 1 + D/(M(M+1)) > 1 + 1/((k+1)M).

**3. Positivity.** If P(G,k) > 0 and p >= n^2, then H_p is (p+k)-choosable.
By Hall's theorem applied outside a maximal violating set, one may assume that the union of the lists has fewer than p+n colours. Then the lists on G have at least k common colours. Colour G with k of them, then K_p from lists with at least p colours left.

**4. Fixed k.** The harmonic series diverges, so by 2 and 3 r_q(k) = 1 for some q, and by 2 also for all larger q.

**5. All large k at once.** Let e = |E(G)|. The Bonferroni inequalities give P(G,L) >= k^n - e k^(n-1) for all k-assignments L, and P(G,k) <= k^n - e k^(n-1) + e^2 k^(n-2). So r_0(k) >= 1 - C/k^2 with C = 2e^2+2e, for k > C. By 2, after 8C steps the factor gained is at least 1 + 2C/k^2 when k > 8C, and (1 - C/k^2)(1 + 2C/k^2) >= 1. So p = 8C works for all k > 8C.

**6.** Take p larger than 8C and than the q of step 4 for each k <= 8C. QED

## Not checked
Zenodo, Palomar and Semantic Scholar were blocked, and several GitHub searches hit rate limits. Open Math Agents PRs 334332 and 347252 were not opened; by title they concern K_{2*m}.
No separate numerical experiments were run in this folder; route B's `test_lemmas.py` tests its version of step 1.

## References
arXiv:2505.05662; arXiv:2611.28340; arXiv:2610.15132 (still lists the conjecture as open); the repository above.
