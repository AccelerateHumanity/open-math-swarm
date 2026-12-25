# Exactly b irreducible FAT colorings: connected graphs

**Source.** L. Beers, R. Mulas, *Fair and Tolerant (FAT) Graph Colorings*, arXiv:2510.18494v3, Question 8.

**Statement.** Given a positive integer b, is there a graph admitting exactly b irreducible FAT colorings?
Section 2 of the paper fixes "Throughout the paper, we assume that G is connected and has at least 2 vertices", so the graph must be connected. A coloring is a partition into nonempty classes. It is FAT if for some α in [0,1], with β = 1-(k-1)α (and α = 0 if k = 1), every vertex v has α·deg v neighbours in each class not containing v and β·deg v in its own. Irreducible means that no other FAT coloring is finer.

**Verdict.** Yes, with connected graphs, for every b ≥ 1. Proof below; formalized in `solution.lean`.

## Prior art

S. Shaebani, *On The Number of Irreducible FAT Colorings*, arXiv:2606.22374v1 (21 June 2026), was first to answer the question affirmatively. It uses K_n for b = 1, C_6 for b = 2, and for b ≥ 3 the **disconnected** graph K_{b-1} ∪ K_1. It works with arbitrary finite simple graphs and does not discuss connectedness. Under the standing convention of the source, its cases b ≥ 3 therefore do not apply. What is added here is a connected example for every b ≥ 3 (the cases b = 1, 2 are the same as his, and are examples already in the source paper).

## Construction

b = 1: K_2. b = 2: C_6.

b ≥ 3: put n = b-2 ≥ 1. G_b has vertices c, d; y_0,...,y_{n+1}; and u_j, v_j, p_j, q_j for j < n. Edges: every y_i to c and to d; paths c-u_j-v_j-d; triangles c p_j q_j. It is connected, deg c = 4n+2, deg d = 2n+2, and all other degrees are 2.

**Theorem.** The irreducible FAT colorings of G_b are exactly the n+2 = b two-class colorings P_i whose classes are {c, all u_j, all y_k with k ≠ i} and {d, y_i, all v_j, p_j, q_j}.

*P_i is FAT with α = β = 1/2.* The two neighbours of each degree-2 vertex (c,d for y; c,v_j for u_j; u_j,d for v_j; c,q_j for p_j; c,p_j for q_j) are in different classes. In the class of c, the vertex c has (n+1)+n = 2n+1 of its 4n+2 neighbours, and d has n+1 of its 2n+2.

*Classification.* Let P be FAT with k ≥ 2 classes; write x~y for "same class". As G is connected, α > 0 (if α = 0, adjacent vertices share a class). Also β ≥ 0 and α+β ≤ 1. Let w have degree 2 with neighbours a, b.

(i) If a~b then α = 1 and β = 0. Indeed, if w were in their class, β = 1, contradicting α > 0; so w is outside and 2 = 2α.
(ii) If a≁b then α = 1/2: one of the classes of a, b misses w and contains exactly one neighbour of w.
(iii) Every class not containing w contains a or b, since α > 0.

1. α = 1/2. Otherwise, by (ii) at p_0, c~q_0, so β = 0 by (i). But q_0 and c are adjacent, a contradiction with β = 0.
2. By (i), the two neighbours of each degree-2 vertex are in different classes: c≁d, c≁v_j, u_j≁d, c≁q_j, c≁p_j.
3. y_0 ~ c or y_0 ~ d. Otherwise y_0 has no neighbour in its class, so β = 0 and no y_i is in the class of c or d. By (iii) at y_i, the class of y_0 contains y_i, for all i. That class misses d and contains at least n+2 neighbours of d, but it should contain (2n+2)/2 = n+1.
4. Every w has w~c or w~d: if w~y_0 use 3, otherwise use (iii) at y_0. So there are exactly two classes, those of c and d.
5. By 2, the u_j are with c, and the v_j, p_j, q_j are with d. The class of c contains exactly n+1 neighbours of d. None is a v_j, so exactly n+1 of the n+2 vertices y_i are with c. Hence P = P_i for some i.

*Counting.* The one-class coloring is refined by P_0, so it is reducible. The P_i are pairwise distinct and none refines another (all have two classes). So each P_i is irreducible, and there are exactly b irreducible colorings. ∎

**b = 1.** On K_2 the partitions are the one-class one and the discrete one; both are FAT and only the discrete one is irreducible.

**b = 2.** On C_6 (vertices Z/6) let P be FAT with k ≥ 2 classes. If v+1 ~ v-1 for some v, then α = 1 by (i), so by (ii) this holds for all v, and P is coarser than or equal to the partition mod 2. Otherwise no two vertices at distance 2 are in one class. If v+3 ≁ v, then by (iii) at v+3 the class of v contains v+2 or v+4, a contradiction; so v+3 ~ v for all v and P is coarser than or equal to the partition mod 3. Both partitions are FAT (α = 1, resp. α = 1/2, β = 0) and neither refines the other, so they are exactly the irreducible colorings.

## Verification

- `check.py` counts by exhaustive search: K_2 gives 1, C_6 gives 2, G_3 gives 3 (over all partitions of the 9 vertices). With the bound k ≤ δ+1 (Proposition 2.8 of the source), G_3 gives 3 and G_4 gives 4, with exactly the colorings P_i.
- `solution.lean`: complete formalization of statement and proof, for connected graphs with at least two vertices.

## Uncertainties

The mathematics is fully checked. On novelty: GitHub search was partly rate-limited; Zenodo, the Palomar registry and Semantic Scholar could not be opened. arXiv:2512.11153, 2511.14871 and 2604.21665 were searched for the word "irreducible" only (no occurrence).

## References

- arXiv:2510.18494 (Beers, Mulas); arXiv:2606.22374 (Shaebani).
