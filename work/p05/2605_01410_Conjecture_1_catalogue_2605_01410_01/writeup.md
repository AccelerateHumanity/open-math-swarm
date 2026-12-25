# Conjecture 1 of "Facial diagrams and cycle double cover" is false, also asymptotically

**Source.** B. Ghanbari and R. Šámal, *Facial diagrams and cycle double cover*, arXiv:2605.01410v1, Section 4, Conjecture 1.

**Statement.** In a random embedding of a bridgeless cubic graph G with m edges, the expected numbers of (1) bad singular edges, (2) good singular edges and (3) regular edges are each m/3.

Conventions. An embedding is a pair (π, λ) of a rotation system and a signature, uniform over all pairs. The paper does not spell out the distribution; this is the natural reading. An edge is singular if one facial walk traverses it twice. It is bad singular if the two traversals have opposite directions and good singular if they have the same direction. Otherwise it is regular. By the paper's Lemma 2.1, changing the rotation at a vertex is the same as twisting its three edges. So for every fixed π, averaging over λ alone gives the same expectations. Write E[bad] for the expected number of bad singular edges.

**Verdict.** False.

1. For K4 (m = 6), E[bad] = 27/16, not 2. This is proved in Lean (`solution.lean`).
2. The deviation is not a bounded error. For an infinite family of simple bridgeless cubic graphs, E[bad]/m tends to 3/8, and E[bad] > m/3 from 24 edges on. So the asymptotic version E[bad] = m/3 + O(1) (or + o(m)) is false too, and so is the weaker inequality E[bad] ≤ m/3, which is all that the paper's proof of Theorem 4.1 uses.
3. For every loopless cubic graph, E[bad] ≥ m/4, with equality for the theta graph.

The *conclusion* of Theorem 4.1 (some embedding has at most m/3 singular edges) is not affected: the paper records a referee's unconditional proof.

## 1. K4

Fix π. Over the 64 signatures the total number of bad singular edges is 108, so E[bad] = 108/64 = 27/16. By twisting, E[good] = E[regular] = (6 − 27/16)/2 = 69/32. So all three parts fail. `exact.cpp` enumerates the 64 signatures, and with the argument `full` all 1024 pairs (total 1728 = 16·108). The Lean proof does the same count: it transfers all rotation systems to one by local flips, and evaluates the 64 remaining cases in the kernel. It refutes part (1), which refutes the conjecture.

The theta graph (m = 3, a multigraph) gives E[bad] = 3/4 and is checkable by hand from Section 3.

## 2. Rings of diamonds

Let D be the diamond, K4 minus an edge, with vertices 0,1,2,3 and edges 01, 02, 12, 13, 23. Let R_k (k ≥ 2) consist of k disjoint copies of D in a ring, vertex 3 of each copy joined to vertex 0 of the next. R_k is a simple bridgeless cubic graph with n = 4k and m = 6k, so m/3 = 2k.

**Theorem.** E[bad](R_k) = k ( 9/4 − (9/16)(23/32)^(k−1) ).

*Proof.* Fix π and take λ uniform, so all twists are independent. Each edge has two sides. A copy of D has two outer edges, so four strands leave it, two at the left (L1, L2) and two at the right (R1, R2). Following the facial walks inside the copy pairs up these four ends. The copy is *separating* if the pairs are L1L2 and R1R2, and *through* if each L is paired with an R. The type depends only on the five inner twists. Hence the types of different copies are independent, and each copy is through with the same probability q.

*Ring edges.* Let e be a ring edge.
- If all copies are through, a walk that crosses e to the right keeps going right forever, so no walk crosses e in both directions, and e is not bad.
- If some copy is separating, consider the walk that crosses e to the right along one side of e. It passes through copies until the first separating copy, where it turns back. It then comes back through the same copies on the other strand and crosses e to the left. So e is bad.

Hence P(e bad) = 1 − q^k.

*Inner edges of a copy.* What the walks do inside a copy C depends only on its inner twists and on how the rest of the graph pairs the four outer ends of C.
- If one of the other k−1 copies is separating, the outer pairing is L1L2, R1R2.
- If all the others are through, the outer pairing joins the L ends to the R ends in one of the two possible ways. A twist of one ring edge interchanges the two ways, and ring twists are independent of everything else, so they are equally likely.

Let t_S be the expected number of bad inner edges in the first case, and t_T the average over the two ways in the second. Then the expected number of bad inner edges of C is (1 − q^(k−1)) t_S + q^(k−1) t_T.

Enumerating the 32 inner twists (`verify_family.py`) gives q = 23/32, t_S = 5/4, t_T = 45/32. Summing over the k copies,

E[bad] = k [ 1 − q^k + t_S + q^(k−1)(t_T − t_S) ] = k [ 9/4 + q^(k−1)(45/32 − 40/32 − 23/32) ] = k [ 9/4 − (9/16) q^(k−1) ]. ∎

**Corollary.** E[bad](R_k) − m/3 = k ( 1/4 − (9/16)(23/32)^(k−1) ). This is positive exactly when (23/32)^(k−1) < 4/9, that is for k ≥ 4, and it grows like k/4 = m/24. So E[bad]/m → (9/4)/6 = 3/8.

**Independent check.** Direct enumeration of all signatures of R_k with `exact.cpp`, which does not use the decomposition:

| k | m | E[bad], direct and by formula | m/3 |
|---|---|---|---|
| 2 | 12 | 945/256 = 3.6914 | 4 |
| 3 | 18 | 96309/16384 = 5.8782 | 6 |
| 4 | 24 | 1070145/131072 = 8.1646 | 8 |

For k = 4 the enumeration covers all 2^24 signatures (total 136978560).

## 3. A general lower bound

**Proposition.** For every loopless cubic graph (parallel edges allowed), E[bad] ≥ m/4.

*Proof.* Fix a vertex v, fix π, and fix the twists of all edges not at v. The three edges at v have six sides, 1, 1', 2, 2', 3, 3'. Condition on the twists of the edges at v up to a uniform element of the group T = (Z/2)^3 that twists these edges independently. This is allowed because λ is uniform. Apply T next to v. Then the walks away from v define a fixed perfect matching M on the six sides, the corners at v define another one, C = {1'2, 2'3, 3'1}, and T acts on M by swapping i and i'. The union of C and T-translates of M describes the walks through v. (An edge from v to a neighbour w, or a parallel edge, causes no difficulty: it is cut next to v.)

Let j be the number of i with ii' in M. Then j is 3, 1 or 0. Up to the symmetries permuting the edges and T, there are three cases.

- j = 3 (1 matching). The walk leaving along i returns along i'. All three edges are bad for every element of T: average 3.
- j = 1 (6 matchings). Say 11' is in M. Edge 1 is always bad, because the walk that leaves along one of its sides comes back along the other. Edges 2 and 3 are never bad (they are both regular for half of T and both good for the other half): average 1.
- j = 0 (8 matchings). T permutes these 8 matchings simply transitively, so the average is over all 8. For M = C all three edges are regular. For M = {12', 23', 31'} all three are bad. For the three matchings that differ from C by one swap, no edge is bad. For the three that differ from {12', 23', 31'} by one swap, exactly one edge is bad. The average is (0 + 3 + 0 + 3)/8 = 3/4.

`verify_family.py` confirms these averages for all 15 matchings. So with p_j the probability of case j at v, the expected number of bad edges at v is 3p_3 + p_1 + (3/4)p_0 ≥ 3/4. Summing over the n vertices counts each edge twice, so E[bad] ≥ 3n/8 = m/4. ∎

For the theta graph, only j = 0 occurs (the walks leaving v along edge i go directly through the other vertex to a different edge), so E[bad] = m/4 = 3/4.

The same identity explains the value m/3: if the 15 matchings were equally likely, the average at v would be (3 + 6 + 6)/15 = 1, which gives n/2 = m/3. This is a heuristic for graphs with few short cycles, not a proof.

## What remains uncertain

- Nothing in the disproof. Part 1 is checked in Lean. Parts 2 and 3 are proved above, with finite enumerations done by computer (32 twists; 15 matchings times 8 twists), but they are not formalized.
- Not settled: whether E[bad]/m → 1/3 for random cubic graphs or for girth tending to infinity, and the exact range of E[bad]/m for bridgeless cubic graphs. Small cases tried here with E[bad] < m/3 include K4, K33, the prism, the Petersen graph and rings of 2 to 6 digons.
- The Lean statement assumes G simple and connected, which the paper leaves implicit. Since K4 is simple and connected, the disproof covers the readings without these assumptions.

## Prior art

`cloud/prior.py` (trackers, GitHub, local copy of recent arXiv papers) and two web searches found the source, the related paper by the same authors (*Approximate cycle double cover*, arXiv:2511.07285, seen only as a search extract) and no settlement. Some GitHub searches hit a rate limit. Zenodo, Semantic Scholar and the Palomar registry could not be opened. The failure for theta, K4 and K33 was first noted in this project's own scouting pass.

## Files

- `solution.lean`: definitions, statement and disproof (K4).
- `exact.cpp`: exact enumeration for any small cubic graph. Compile with `g++ -O2 exact.cpp -o exact`; run `python3 graphs.py | ./exact`, or `./exact full` for all rotation systems too.
- `graphs.py`: inputs, including rings of digons and diamonds.
- `verify_family.py`: q, t_S, t_T, the closed form, and the vertex averages.

## References

- B. Ghanbari, R. Šámal, *Facial diagrams and cycle double cover*, arXiv:2605.01410.
- B. Mohar, C. Thomassen, *Graphs on Surfaces*, Johns Hopkins University Press, 2001 (the (π, λ) notation, as cited in the source).
