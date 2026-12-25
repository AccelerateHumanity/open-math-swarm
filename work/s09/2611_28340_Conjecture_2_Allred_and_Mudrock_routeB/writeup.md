# Allred-Mudrock conjecture on K_p v G: already solved

**Source.** arXiv:2611.28340, Conjecture 2 = Conjecture 6 of S. Allred, J. A. Mudrock, *Enumerative Chromatic Choosability*, arXiv:2505.05662.

**Statement.** For every finite (nonempty, simple) graph G there is p in N such that P_l(K_p v G, m) = P(K_p v G, m) for all m in N.

## Verdict: already_solved (true)

Public repository https://github.com/3956418278-dotcom/allred-mudrock-lean4 , commit e538606, dated 27 November 2026 (GitHub account 3956418278-dotcom; no personal name given): written proof (`docs/PROOF_EN.md`) and Lean 4 / Mathlib formalization (`allred_mudrock_join_conjecture`, `allred_mudrock_join_eq_inf` in `JoinECC.lean`), with an explicit bound: every p >= D(1 + 2^(n+1) M0 (M0+1)) works, where M0 = 2^(e+1), D = n^2 + 2 n M0 + M0.

What we checked:
- The written proof was read step by step (join preservation; Donner threshold by inclusion-exclusion; switching lemma on K_p; fixed-m theorem; assembly). No gap found.
- The Lean definitions and the final statements were read and say what the conjecture says. A keyword search found no sorry, admit, axiom or native_decide.

What we did not check: the Lean code was not compiled here (we do not run downloaded code), and only the statements and the final assembly were read, not every Lean proof. No peer review or independent confirmation of the repository was found. Two Open Math Agents pull requests (334332, 347252) could not be opened; by title they concern K_{2*m}.

## An independent, shorter argument (not formalized; no priority claimed)

It was found before the repository was, and supports the same conclusion by a different route.

Let n = |V(G)|, H_p = K_p v G, m = p + k. For k < chi(G) both sides are 0. For k >= k0(G) equality holds for G itself (Donner), and passes to every H_p by the theorem P_l(G,k) = P(G,k) => P_l(K_1 v G, k+1) = P(K_1 v G, k+1). That theorem also makes the property at fixed k monotone in p. So it suffices to find, for each of the finitely many k with chi(G) <= k < k0(G), one p that works. Fix k.

**Lemma 1.** Let L be an m-assignment of H_p, A a set of m colours, D = sum_v |A \ L(v)|. If D <= p-1, then P(H_p, L) >= Z := P(H_p, m).
*Proof.* In a uniform random proper A-colouring each vertex is uniform on A, so at least (1 - D/m) Z of them are L-colourings. For a vertex v and d in L(v) \ A, take the colourings with v -> d and all other vertices properly coloured from A; there are P(H_p - v, m) of them, and by the same symmetry at least a fraction 1 - D/m are L-colourings. Every v sees a clique of size at least p-1, so Z <= (k+1) P(H_p - v, m). These families are disjoint, and there are D pairs (v,d). Hence P(H_p, L) >= Z (1 - D/m)(1 + D/(k+1)), which is >= Z when D <= m-k-1 = p-1. QED

**Lemma 2.** Let g_p = P_l(H_p, p+k) / P(H_p, p+k). Then g_p >= min(1, g_{p-1} (1 + p/(m(m-1)))), m = p+k.
*Proof.* Let L be an m-assignment, w in K_p, A = L(w), D as above. If D <= p-1 use Lemma 1. Otherwise colour w by c in A and delete c from the other lists. The lists on H_{p-1} have size m-1, or m at the vertices v with c not in L(v). Averaging over the deletion of one colour from a list of size m multiplies the lower bound by m/(m-1); doing this at every such v gives a factor of at least 1 + #{v : c not in L(v)}/(m-1). Now average over c in A, using P(H_p, m) = m P(H_{p-1}, m-1). The factor is 1 + D/(m(m-1)) with D >= p. QED

**Lemma 3.** g_p > 0 for p >= n^2 (a form of Ohba's theorem).
*Proof.* Take a maximal X in V(H_p) with |L(X)| < |X| (X empty if there is none), where L(X) is the union of its lists. By maximality Hall's condition holds for the vertices outside X with the colours outside L(X), so they get distinct colours outside L(X). Inside X there are at most p+n-1 colours, so the lists of X n V(G) have at least p+k-n^2 >= k common colours. Colour X n V(G) properly with k of them (k >= chi(G)), then X n K_p greedily from lists with at least p colours left. QED

As the sum of p/((p+k)(p+k-1)) diverges, Lemmas 2 and 3 force g_p = 1 for some p. QED

`test_lemmas.py` tested Lemma 1, the averaging identity and the bound Z <= (k+1) P(H_p - v, m) on 1680 random list assignments of small graphs, with no failure.

## References
- S. Allred, J. A. Mudrock, arXiv:2505.05662.
- S. Allred et al., arXiv:2611.28340.
- arXiv:2610.15132, Cones of Theta Graphs are Enumeratively Chromatic-Choosable (still lists the conjecture as open).
- github.com/3956418278-dotcom/allred-mudrock-lean4, commit e538606.
