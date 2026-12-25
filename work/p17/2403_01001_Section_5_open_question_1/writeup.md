# An optimal burning sequence need not contain a minimum lazy burning set

**Source.** A. Burgess, C. Jones, D. Pike, *Extending Graph Burning to Hypergraphs*, arXiv:2403.01001v2, Section 5, open question 1:
"Given an optimal burning sequence S = (x_1, ..., x_{b(H)}), does there always exist a subset of {x_1, ..., x_{b(H)}} that is a minimum lazy burning set? This is certainly true when H is a graph."

**Verdict.** No. There is a connected, simple, 3-uniform counterexample with 6 vertices and 4 edges, checked in Lean 4 (`solution.lean`). A family (Theorem 2, proved by hand, not in Lean) shows that the discrepancy can be as large as is possible at all.

## Definitions (as in the paper)

F_0 is empty. In round r, simultaneously: a vertex v catches fire if some non-singleton edge {v,u_1,...,u_k} has all u_i in F_{r-1}; and the arsonist sets fire to a source x_r. F_r is the set on fire at the end of round r. The sequence is *valid* if x_r is not in F_{r-1} for each r. (A source may catch fire by propagation in its own round; it is then called redundant.) A *burning sequence* is a valid sequence after whose last round everything is on fire; it is *optimal* if its length is minimum, b(H). A *lazy burning set* burns everything by propagation alone; b_L(H) is the minimum size of one.

## Theorem 1

Let V = {0,1,2,3,4,5} and E = { {1,2,3}, {0,2,4}, {0,3,4}, {0,1,5} }. Then b(H) = 4, b_L(H) = 2, S = (1,5,2,3) is an optimal burning sequence, and no subset of {1,2,3,5} is a minimum lazy burning set.

*Proof.*

- *S is a burning sequence.* F_1 = {1}, F_2 = {1,5}. In round 3, vertex 0 burns through {0,1,5} and 2 is the source: F_3 = {0,1,2,5}. The source 3 is not in F_3. In round 4, vertex 4 burns through {0,2,4}, and 3 burns: F_4 = V.
- *b(H) >= 4.* All edges have size 3, so nothing propagates in rounds 1 and 2, and |F_2| <= 2. In round 3 a vertex catches fire only through an edge containing both vertices of F_2. No pair of vertices lies in more than two edges, so |F_3| <= 2 + 2 + 1 = 5 < 6.
- *b_L(H) = 2.* One vertex burns nothing, since all edges have size 3. The set {0,2} burns 4 (edge {0,2,4}), then 3 ({0,3,4}), then 1 ({1,2,3}), then 5 ({0,1,5}).
- *No 2-subset of {1,2,3,5} is lazy burning.* {1,2}, {1,3}, {2,3} burn {1,2,3} and stop, since every other edge meets {1,2,3} in one vertex. {1,5} burns {0,1,5} and stops, since every other edge meets {0,1,5} in one vertex. {2,5} and {3,5} lie in no edge. QED

The minimum lazy burning sets are {0,2}, {0,3}, {0,4}, {2,4}, {3,4}. The smallest lazy burning subsets of S have size 3, for example {1,2,5}.

## Theorem 2 (the gap is as large as possible)

If H has no isolated vertices and |V| >= 2, then every optimal burning sequence contains a lazy burning set of size b(H) - 1: omit the last source (proof of Theorem 2.6 in the paper). This cannot be improved, even when b_L(H) = 1:

**Theorem 2.** For every k >= 2 there is a connected simple hypergraph H_k with b_L(H_k) = 1 and b(H_k) = k+1, and an optimal burning sequence S for which every lazy burning set contained in S has at least k = b(H_k) - 1 elements.

*Construction.* Let L = k^2+1, A = {a_1,...,a_k}, Z = {z_1,...,z_L}, and V = A + {w} + Z (disjoint union). The edges are {z_j,z_{j+1}} for 1 <= j < L; A+{z_j} for 1 <= j <= L; and {x}+Z for x in A+{w}. Take S = (a_1,...,a_k,w).

*Proof.*

1. *b_L = 1.* From {z_1} the fire runs along the path, and then every x in A+{w} burns through {x}+Z.
2. *S is a burning sequence.* As long as no z is burning and A is not completely on fire, every edge has at least two vertices not on fire. So F_r = {a_1,...,a_r} for r <= k. In round k+1 all z_j burn through A+{z_j}, and w is the source.
3. *b >= k+1.* Suppose a sequence of l <= k sources gives F_l = V. Call the edges {z_j,z_{j+1}} path edges. While fire has spread only through path edges, the burning vertices outside Z are sources, and the burning vertices of Z after round t number at most the sum over i <= t of 2(t-i)+1, which is t^2 (the source of round i reaches path distance at most t-i). So fire must at some time spread through a non-path edge, as otherwise Z has at most l^2 <= k^2 < L burning vertices at the end. Let t <= l be the first round in which this happens; then F_{t-1} has at most (t-1)^2 <= (k-1)^2 vertices in Z.
   - Through {x}+Z: at least L-1 = k^2 vertices of Z are in F_{t-1}, which is impossible.
   - Through A+{z_j}, igniting z_j: all k vertices of A are in F_{t-1}. They are sources of the first t-1 <= k-1 rounds, which is impossible.
   - Through A+{z_j}, igniting some a_i: the other k-1 vertices of A are in F_{t-1} and are sources, and z_j is in F_{t-1}, so at least one source lies in Z. That makes k sources in t-1 <= k-1 rounds, which is impossible.
4. *Lazy burning subsets of S.* Let T be a subset of A+{w} not containing some a_i. Then A+{z_j} has at least the two vertices a_i, z_j outside T, and path edges and the edges {x}+Z have at least two vertices of Z outside T. So nothing propagates, and T is not lazy burning. Every lazy burning subset of S therefore contains A and has at least k elements (A itself is lazy burning). QED

## Computations (not needed for the proofs)

- `verify.py`: brute-force check of Theorem 1. `family.py`: brute-force check of Theorem 2 for k = 2, 3, 4.
- `search.cpp` (sequences restricted to valid ones): no counterexample exists among simple hypergraphs with at most 4 vertices (run for n = 3 and 4; for n <= 2 a simple hypergraph is a graph). On 5 vertices there are some with edge sizes 2 and 3, for example {1,2}, {0,1,2}, {0,1,3}, {0,2,3}, {0,4} with b = 3, b_L = 1 and S consisting of 0, 3, 4. There is no 3-uniform one on 5 vertices; on 6 vertices the fewest edges in a 3-uniform one is 4, as in Theorem 1.
- `linear.py`: no connected *linear* 3-uniform hypergraph with 5 to 8 vertices is a counterexample.

## Lean

`solution.lean` proves `¬ Statement`, where `Statement` is the affirmative answer for all finite hypergraphs with a non-empty vertex set, given as indexed families of edges (parallel, singleton and empty edges allowed, as in the paper). Validity of sequences is part of the definition. The counterexample is that of Theorem 1. The checker accepted it as `own_arXiv_2403_01001_Section_5_open_questi_6fa4b8d8`, with only the axioms propext, Classical.choice and Quot.sound.

## What remains uncertain or open

- *Novelty.* Web searches, a GitHub search and text searches of the later papers arXiv:2412.04389, 2408.06283 and 2608.25627 showed no earlier answer. The GitHub repository the-omega-institute/trureturing settles a different question (Bose tripling, from arXiv:2608.25627). Semantic Scholar, Zenodo and the Palomar registry could not be reached, and the thesis of C. Jones (Memorial University, 16214) was seen only in search extracts.
- *Not settled here.* Whether every hypergraph has *some* optimal burning sequence containing a minimum lazy burning set, and whether a linear uniform counterexample exists.

## References

1. A. Burgess, C. Jones, D. Pike, Extending Graph Burning to Hypergraphs, arXiv:2403.01001v2.
2. A. Bonato, C. Jones, T. Marbach, T. Mishura, Z. Zhang, Hypergraph burning, matchings, and zero forcing, arXiv:2412.04389.
3. Proportion-Based Hypergraph Burning, arXiv:2408.06283.
4. A. Burgess, P. Danziger, C. Jones, T. Marbach, D. Pike, Burning Steiner Triple Systems, arXiv:2608.25627.
