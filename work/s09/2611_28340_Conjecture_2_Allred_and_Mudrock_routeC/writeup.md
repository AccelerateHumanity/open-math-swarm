# Allred-Mudrock conjecture on K_p v G: already solved (true)

**Source.** arXiv:2611.28340, Conjecture 2 (= Conjecture 6 of S. Allred, J. A. Mudrock, arXiv:2505.05662).

**Statement.** For every finite, nonempty, simple graph G there is p in N = {1,2,...} with P_l(K_p v G, m) = P(K_p v G, m) for all m in N.

## Verdict: already_solved

Public repository https://github.com/3956418278-dotcom/allred-mudrock-lean4 , commit e5386065f59b633e264a2f982c3a1da896df781d, dated 27 Nov 2026 (GitHub account 3956418278-dotcom; no personal name given). It holds a written proof (`docs/PROOF_EN.md`) and a Lean 4 / Mathlib formalization (`allred_mudrock_join_conjecture`, `allred_mudrock_join_eq_inf`) with an explicit p. The repository was located by the route B agent of this project.

Checked on this route: the written proof was read in full (join preservation, inclusion-exclusion threshold m >= 2^(e+1), switching lemma on K_p, fixed-m theorem, assembly) and no gap was found. The Lean definitions and final statements were read and match the conjecture. A keyword search found no sorry, admit, axiom or native_decide.

Not checked: the Lean code was not compiled here, and the Lean proofs before the final assembly were not read. No peer review of the repository is known to us.

Open Math Agents item `complete-bipair-multipartite-enumerative-choosability`: its problem statement concerns whether every K_{2*r} is enumeratively chromatic-choosable. That is a different question. Its Lean proof was not examined.

## A second proof (derived before the repository was seen; not formalized; no priority claimed)

Lemmas 1-3 essentially coincide with the argument in the route B folder. The treatment of large d (Lemma 4) avoids Donner's theorem.

Notation: n = |V(G)|, e = |E(G)|, H_p = K_p v G, m = p+d, r_p(d) = P_l(H_p,p+d)/P(H_p,p+d) for d >= chi(G). For m < p+chi(G) both functions vanish. Always r_p(d) <= 1.

**Lemma 1.** Let L be an m-assignment of H_p, A an m-set of colours, t_v = |A \ L(v)|, T = sum t_v. If T <= p-1 then P(H_p,L) >= P(H_p,m).
Proof. Put P = P(H_p,m). By symmetry of the colours of A, exactly P/m proper A-colourings give v the colour c. So at least P(1-T/m) proper A-colourings respect L. Next, for a vertex v and c in L(v)\A (t_v choices) colour v with c and the rest properly from A. There are P(H_p-v,m) such colourings, and by the same symmetry at least a fraction 1-T/m respect L. Each v is adjacent to a clique on at least p-1 vertices, so a colouring of H_p-v extends to v in at most m-(p-1) = d+1 ways, and P <= (d+1)P(H_p-v,m). All these families are disjoint. Hence P(H_p,L) >= P(1-T/m)(1+T/(d+1)), which is >= P when T <= m-d-1 = p-1. QED

**Lemma 2.** For p >= 1, r_p(d) >= min(1, r_{p-1}(d)(1 + p/(m(m-1)))), m = p+d >= 2 (H_0 = G).
Proof. Let u be a vertex of K_p, A = L(u), T as above. If T <= p-1 use Lemma 1. Otherwise T >= p. Colour u with c in A and delete c from the other lists. These have size m-1, or m at the j_c vertices whose list misses c. Averaging over the deletion of one colour from each list of size m, the number of colourings is at least P_l(H_{p-1},m-1)(m/(m-1))^{j_c} >= P_l(H_{p-1},m-1)(1+j_c/(m-1)). Sum over c, use sum_c j_c = T and P(H_p,m) = m P(H_{p-1},m-1). QED
(If m = 1 then p = 1 and d = 0, which is excluded as d >= chi(G) >= 1.)
In particular r_p(d) is nondecreasing in p, and once it is 1 it stays 1.

**Lemma 3.** r_p(d) > 0 for d >= chi(G), p >= n^2.
Proof. Let X be a maximal vertex set with |L(X)| < |X| (empty if none), L(X) the union of its lists. By maximality Hall's condition holds for the vertices outside X and the colours outside L(X), so these vertices get distinct colours outside L(X). If X is nonempty, |L(X)| <= p+n-1, so each list in X misses at most n-1 colours of L(X), and the at most n lists of X in V(G) have at least p+d-n^2 >= d common colours (if X meets V(G)). Colour that part of G properly with d of them, then the vertices of X in K_p greedily: each has at least p colours left. QED

**Lemma 4.** If p >= 3e and d >= max(p,2e,1), then r_p(d) = 1.
Proof. Greedy colouring in a fixed order with back-degrees b_i gives P_l(G,d) >= prod(d-b_i) >= d^n - e d^(n-1) >= d^n/2. For a map f: V(G) -> [d] with x monochromatic edges, [x=0] <= 1 - x + C(x,2). Summing over f, P(G,d) <= d^n - e d^(n-1) + C(e,2)d^(n-2). So P(G,d)/P_l(G,d) <= 1 + e^2/d^2. If r_p(d) < 1, Lemma 2 applied p times gives r_p(d) >= r_0(d)(1 + sum_{q<=p} q/(p+d)^2) >= r_0(d)(1 + p^2/(8d^2)) >= r_0(d)(1+e^2/d^2) >= 1, as p^2 >= 9e^2. Contradiction. QED

**Conclusion.** Fix d with chi(G) <= d < max(3e,1). By Lemma 3, r_p(d) > 0 from some p on. As sum_p p/((p+d)(p+d-1)) diverges, Lemma 2 forces r_p(d) = 1 from some p_d on. Let p be at least 1, 3e and all these finitely many p_d. For d >= max(3e,1): Lemma 4 with p' = 3e gives r_{3e}(d) = 1 (for e = 0 directly r_0(d) = 1), so r_p(d) = 1 by monotonicity. Hence K_p v G is enumeratively chromatic-choosable. QED

`check.py` tests the inequality of Lemma 1 (3136 random cases) and the averaging identity of Lemma 2 (1344 cases) on small graphs without failure.

## Sources not opened
Zenodo, Semantic Scholar and the Palomar registry are blocked on this machine. arXiv:2505.05662 and arXiv:2610.15132 were seen only as search extracts.

## References
- arXiv:2611.28340; arXiv:2505.05662
- github.com/3956418278-dotcom/allred-mudrock-lean4, commit e538606
