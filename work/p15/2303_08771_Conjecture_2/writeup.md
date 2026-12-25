# Conjecture 2 of "Strong arboricity of graphs" is false

**Source.** T. Bartnicki, S. Czerwiński, J. Grytczuk, Z. Miechowicz, *Strong arboricity of graphs*, arXiv:2303.08771v1, Conjecture 2
(journal version: Graphs and Combinatorics 41 (2025), Art. 80, not opened by us).

**Definitions.** Graphs are finite and simple. arb(G) is the least number of colours in an edge colouring without a monochromatic cycle.
A broken cycle is C - e, with C a cycle of G and e an edge of C. zeta(G) is the least number of colours in an edge colouring without a
monochromatic broken cycle (a *strongly woody* colouring). Known from the paper: zeta(G) <= 4 arb(G)^2.

**Conjecture 2.** Every graph G satisfies zeta(G) <= 2 arb(G).

**Verdict.** False. There is a graph with arb(G) = 4 and zeta(G) >= 9. More precisely:

**Theorem 1.** For every k >= 3 there is a graph G with arb(G) = k and zeta(G) >= 3k - 3.

For k >= 4 we have 3k - 3 > 2k, so the conjecture fails for every value k >= 4 of the arboricity.

**Theorem 2.** Every d-degenerate graph (d >= 1) satisfies zeta(G) <= 2d. Hence zeta(G) <= 4 arb(G) - 2 for every graph with an edge.

So the best possible bound in terms of the arboricity k lies between 3k - 3 and 4k - 2. For k = 2 and k = 3 the bound 2k is not decided here.

## Proof of Theorem 1

**Construction.** Let c = 3k - 4 and N = c^k + 1. Take a set S of k vertices and a set V of N vertices, with all edges between S and V. For
each pair {u, w} in V add a new clique B of 2k - 3 vertices and join every vertex of B to u and to w. Call the result G.

**arb(G) = k.** By Nash-Williams it suffices for the upper bound that every nonempty vertex set X spans at most k(|X| - 1) edges. A set of
b <= 2k - 3 vertices of a block B spans b(b-1)/2 edges and sends at most 2b edges to V, together at most b((b-1)/2 + 2) <= kb. If X meets
S ∪ V, then X ∩ (S ∪ V) spans at most k(|X ∩ (S ∪ V)| - 1) edges, because K_{k,N} is the union of k stars, and the vertices of X in the
blocks add at most k edges each. If X lies in the blocks, each part of b >= 1 vertices in one block spans
b(b-1)/2 <= k(b-1) edges, as b <= 2k. For the lower bound, K_{k,N} has kN edges, more than (k-1)(N+k-1), since N > (k-1)^2.

**zeta(G) > 3k - 4.** Suppose there is a strongly woody colouring with c = 3k - 4 colours. By the pigeonhole principle two vertices u, w of V
satisfy col(su) = col(sw) for all s in S. Let B be the block of {u, w}.

1. The k colours col(su), s in S, are different: if col(su) = col(tu) for s != t, the 4-cycle s u t w is monochromatic.
2. The 2k - 3 colours col(uz), z in B, are different: if col(uz) = col(uz'), the path z u z' is a monochromatic broken triangle.
3. col(su) != col(uz) for s in S, z in B: otherwise the path w s u z is monochromatic, since col(ws) = col(su), and it is the 4-cycle
   w s u z minus the edge zw.

So the edges at u have at least k + (2k - 3) = 3k - 3 colours, a contradiction. QED

For k = 4: c = 8, N = 4097, the blocks are K_5, and zeta(G) >= 9 > 8 = 2 arb(G).

## Proof of Theorem 2

Order the vertices so that each vertex has at most d earlier neighbours, and direct each edge from its later to its earlier end. We give each
arc an index in {1, ..., d}, vertex by vertex. Let v be the next vertex, with earlier neighbours s_1, ..., s_m (m <= d) from oldest to newest.
Index the arcs v s_1, v s_2, ... in this order; for v s_j avoid the indices of v s_1, ..., v s_{j-1} and the indices of all arcs s_l s_j with
l > j. At most (j-1) + (m-j) <= d - 1 indices are forbidden, so there is a choice.

Each vertex has at most one outgoing arc of index i, and it goes to an earlier vertex. So the arcs of index i form a forest F_i, rooted with
parents earlier. Colour an arc x -> s of F_i by i and the parity of the depth of x in F_i. This uses 2d colours. A component of a colour
class consists of a vertex s and some of its children in F_i. It is a star, and it is an induced subgraph: if two of the children, x and y,
were adjacent, say with y earlier than x, then the index i of y s was forbidden for x s. So every component of a colour class is an
induced tree. A monochromatic broken cycle would be a path in one component whose ends are joined by a further edge of G, which is
impossible.

If arb(G) = k >= 1, every subgraph on n >= 1 vertices has at most k(n-1) edges, so it has a vertex of degree at most 2k - 1, and G is
(2k-1)-degenerate. Hence zeta(G) <= 4k - 2. QED

**Remark (sharpness for degenerate graphs).** For d >= 2 the bound 2d is attained. With c = 2d - 1 colours, take K_{d,N} with
N = (d-1) c^d + 1, and for each d-set in the large class add c^d + 1 new vertices joined to it. This graph is d-degenerate. Some d vertices
of the large class have equal colours to the small class, d different ones as in step 1. Two of the new vertices joined to these d have equal
colours to them, again d different ones. As in step 3 (d >= 2), none of these equals one of the first d colours. So 2d colours are needed.
Since col(G) - 1 is the degeneracy, zeta(G) <= 2(col(G) - 1) is a correct replacement for Conjecture 3 of the paper.

## Lean

`solution.lean` proves `¬ Statement` (Lean 4, Mathlib) with the graph for k = 4, N = 4097. The local checker accepted it as
`own_arXiv_2303_08771_Conjecture_2_fbf1662f`; axioms `propext`, `Classical.choice`, `Quot.sound`. For convenience its graph has a block for
every ordered pair (a, b), also for a = b. The bound arb <= 4 is proved by an explicit colouring. Theorem 1 for general k, Theorem 2 and the
remark are not formalized.

## Numerical check

`verify.py` (python-sat, networkx) finds the table of four forests used in Lean. It confirms by SAT that the local gadget (S, u, w, one block,
equal colours at u and w) has no strongly woody colouring with 3k - 4 colours and has one with 3k - 3, for k = 3 and 4. It also runs the
colouring of Theorem 2 on 1200 random d-degenerate graphs with d <= 6. The proofs do not use it.

## Prior art

No refutation of Conjecture 2 was found by web searches. kolinhuang0427/open-math-results refutes Conjecture 3 with a 9-vertex graph;
Left to Solve treats a theorem of the paper only. Not searched: Zenodo, the Palomar registry, Semantic Scholar and citing papers (unreachable);
GitHub searches by content were rate-limited. The journal version was not read, so it may have changed or dropped the conjecture.

## References

* arXiv:2303.08771.
* C. St. J. A. Nash-Williams, *Edge-disjoint spanning trees of finite graphs*, J. London Math. Soc. 36 (1961) 445-450.
* github.com/kolinhuang0427/open-math-results, target bartnicki-2303.08771-conj3.
