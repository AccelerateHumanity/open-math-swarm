# Conjecture 1.11 of arXiv:2401.10344 is false

**Source.** J. Cooper, D. N. Desai, A. Sahay, *Principal eigenvectors and principal ratios in hypergraph Turán problems*, arXiv:2401.10344v1, Conjecture 1.11 (text read in full where relevant: Sections 1 and 7).

**Verdict.** Disproved. There is a counterexample with r = 4, k = 1 (7 edges, 10 vertices; checked in Lean, `solution.lean`), and one for every r >= 4 and 1 <= k <= r-3 (proof below, not formalised).

## Statement and conventions

- A *k-bridge* of an r-graph H is an edge e for which there is a partition V(H) = A ⊔ B such that e is the unique edge with |e∩A| >= k and e∩B nonempty. H is *k-bridgeless* if it has none.
- An r-graph G with at least one edge is *k-tight* if for every proper subset U of V(G) that contains an edge there is an edge e with k <= |e∩U| <= r-1.
- F(H) is the family of H-free r-graphs (no copy as a not necessarily induced subgraph). It is a *k-tight family* if every edge-maximal member is k-tight.

**Conjecture 1.11.** Let H be a connected r-graph and 1 <= k <= r-1. Then H is k-bridgeless if and only if F(H) is a k-tight family.

Known from the paper: "=>" (Theorem 1.10); the case r = 2 (Corollary 1.12); "<=" for k-plateaued H (Theorem 7.1).

Two points of reading:

1. Definition 1.4 speaks only of graphs with an edge. On fewer than r vertices the only r-graph is edgeless, and it is edge-maximal; counting it as "not k-tight" would make every F(H) non-tight (when H has an edge) and contradict Theorem 1.10. So, as clearly intended, G ranges over graphs on at least r vertices.
2. The paper words "edge-maximal" as "for any G' on the same vertex set, G' ∈ F(H) implies G' ⊆ G". Read literally this asks for a greatest member. The intended meaning, used in the paper's proofs, is that no edge can be added. A greatest member is also maximal, so the counterexample works under either reading.

## The counterexample with r = 4, k = 1

H0 has vertices 0,...,9 and edges

    0134, 0234, 1234,   0125,   5689, 5789, 6789.

It is connected. The edge e = 0125 is a 1-bridge: take A = {0,1,2,3,4}; it is the only edge meeting both A and its complement. So H0 is not 1-bridgeless. We show that F(H0) is a 1-tight family.

**Lemma.** Let V(H0) = A ⊔ B be such that exactly one edge h meets both A and B. Then |h∩A| ≠ 2, and if |h∩A| = 3 then |B| >= 2.

*Proof.* Put C1 = {0,...,4}, C2 = {5,...,9}. Each Ci carries three 4-sets of a 5-set. If A splits Ci into two nonempty parts, a 4-subset of Ci fails to meet both parts only if one part is a single vertex and the 4-set is its complement. So at least two edges inside Ci meet both A and B, contrary to assumption. Hence A is a union of some of C1, C2, and since something crosses, {A,B} = {C1,C2}, h = e, |h∩A| is 3 or 1, and |B| = 5. ∎

**Proposition.** Every edge-maximal H0-free 4-graph G on at least 4 vertices is 1-tight.

*Proof.* G has an edge, since a 4-graph with one edge is H0-free. Suppose G is not 1-tight. Then there is a proper subset U of V(G), containing an edge (so |U| >= 4), such that no edge of G meets both U and W = V(G) \ U; and W is nonempty.

Choose a 4-set f with |f∩U| = 2 if |W| >= 2, and with |f∩U| = 3 if |W| = 1. It meets both U and W, so f is not in G. By maximality G + f contains a copy of H0, which must use f. Identify the copy with H0 and let A, B be the sets of its vertices in U and in W. All its edges except f lie in G, so f is the only one meeting both A and B. By the Lemma, |f∩U| ≠ 2, and if |f∩U| = 3 then |W| >= |B| >= 2. Both choices are contradictory. ∎

So F(H0) is 1-tight while H0 is connected and 1-bridged. This refutes Conjecture 1.11.

## All r >= 4 and 1 <= k <= r-3

**Theorem.** Let r >= 4, 1 <= k <= r-3, m = r+1. Let H consist of two disjoint complete r-graphs with vertex sets C1, C2 of size m, and one more edge e with r-1 vertices in C1 and one vertex in C2. Then H is connected and k-bridged, and F(H) is a k-tight family.

*Proof.* H is connected, and e is a k-bridge with A = C1, B = C2. Let G be edge-maximal H-free on at least r vertices; as before it has an edge. Suppose U is a proper subset containing an edge such that no edge g of G has k <= |g∩U| <= r-1. Let W be the complement of U; |U| >= r, |W| >= 1.

Put j = r-2 if |W| >= 2 and j = r-1 if |W| = 1, and take an r-set f with |f∩U| = j. As k <= j <= r-1, f is not in G, so G + f contains a copy of H that uses f. Let A, B be its vertices in U, W. Then f is the only edge g of the copy with k <= |g∩A| <= r-1.

*Each |A∩Ci| is either less than k or equal to m.* Suppose a = |A∩Ci| satisfies k <= a <= m-1 and put b = m-a >= 1. Let s = max(k, r-b). Then k <= s <= r-1, s <= a (as r-b <= m-b = a) and r-s <= b. The number of edges inside Ci with exactly s vertices in A is C(a,s)·C(b,r-s). It is 1 only if s = a and r-s = b (because s >= 1 and r-s >= 1), which would give m = r. So there are at least two such edges, a contradiction.

*f = e.* If f were an edge inside Ci, then |A∩Ci| = m would give j = r, and |A∩Ci| < k would give j < k; both are false.

*Conclusion.* If |A∩C1| < k, then j <= (k-1) + 1 = k, but j >= r-2 >= k+1. So C1 ⊆ A, and j >= r-1; hence j = r-1, |W| = 1, and the vertex of e in C2 lies in B. So |A∩C2| ≠ m, thus |A∩C2| < k and |W| >= |B| >= m-k+1 >= 2, a contradiction. ∎

## What remains open

- For r = 3, k = 1 the conjecture is true. By Theorem 1.10 only "<=" is needed. Let H be connected with a 1-bridge e for the partition A ⊔ B, and t = |V(H)|. If t = 3, H is a single edge, every member of F(H) is edgeless, and F(H) is not 1-tight. If t >= 4, take an edge-maximal H-free graph G containing two disjoint complete 3-graphs on t-1 vertices each, on 2(t-1) vertices (their union is H-free because H is connected). An edge of G meeting both would split 2|1 between them. As |A|, |B| <= t-1 and e also splits 2|1 between A and B (in some order), H would embed in G. So no edge crosses, and G is not 1-tight.
- The cases k = r-2 with r >= 4 and k = r-1 with r >= 3 (in particular r = 3, k = 2) are not decided here. The construction above does not cover them.

## Verification

- `solution.lean`: full formal statement and disproof (r = 4, k = 1), no `sorry`. The finite check in the Lemma is done by kernel evaluation.
- `check_general.py`: enumerates all A ⊆ V(H) and confirms the finite part of both arguments for H0 and for the general H with r <= 7. In its output, True for a "not claimed" pair does not decide that pair.

## Prior art

No earlier resolution was found: our tracker lookup and GitHub issue search returned nothing, and three web searches found only the source paper and unrelated work. Not searchable from this machine: Zenodo, Semantic Scholar (citing papers), the Palomar registry; the GitHub repository search was refused by a rate limit. The idea of the counterexample (complete graphs on 5 vertices in place of the three-edge pieces) came from an earlier scouting note of this project.

## References

1. J. Cooper, D. N. Desai, A. Sahay, arXiv:2401.10344.
2. V. Nikiforov's work on analytic methods for uniform hypergraphs, cited in [1] as the source of the notion of k-tightness (not consulted).
