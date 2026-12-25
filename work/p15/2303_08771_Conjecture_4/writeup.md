# Conjecture 4 of "Strong arboricity of graphs" is false

**Source.** T. Bartnicki, S. Czerwiński, J. Grytczuk, Z. Miechowicz, *Strong arboricity of graphs*, arXiv:2303.08771v1, Conjecture 4
(journal version: Graphs and Combinatorics 41 (2025), Art. 80, not opened by us).

**Definitions.** Graphs are finite and simple. arb(G) is the least number of colours in an edge colouring without a monochromatic cycle.
A broken cycle is C - e, with C a cycle of G and e an edge of C. zeta(G) is the least number of colours in an edge colouring without a
monochromatic broken cycle.

**Conjecture 4.** For every integer k there is an integer g(k) such that every graph G with arb(G) <= k and girth at least g(k)
satisfies zeta(G) = arb(G).

**Verdict.** False for every k >= 2. (For k <= 1 it is trivially true: G is a forest and has no cycles.)

**Theorem.** For every L >= 2 there is a graph G of maximum degree at most 5 and girth at least L with arb(G) = 2 and zeta(G) >= 3.

Since arb(G) = 2 <= k, these graphs refute the conjecture for every k >= 2.

## Lemma 1 (counting)

*Let G be the union of two edge-disjoint spanning trees on n >= 2 vertices. Then arb(G) = 2 and zeta(G) > 2.*

Proof. G has 2(n-1) > n-1 edges, so it is not a forest, and arb(G) = 2. Suppose a colouring with two colours has no monochromatic broken
cycle. It has no monochromatic cycle either, so both classes are forests, with at most n-1 edges each. Together they have 2(n-1) edges, so
both are spanning trees. Take an edge uv of colour 1 and the path Q from v to u in colour 0. G is simple and uv is not in Q, so
Q + uv is a cycle of G and Q is a monochromatic broken cycle, a contradiction. (One colour is impossible as arb(G) = 2.) QED

(The same proof gives zeta > k for k edge-disjoint spanning trees.)

## Lemma 2 (construction)

*For every L >= 2 there are two edge-disjoint spanning trees on a common vertex set whose union has girth at least L and maximum degree
at most 5.*

Proof. Let M = 3 * 6^L, n = ML, and let P be the path 0, 1, ..., n-1. Order the vertices as v_0, v_1, ..., v_{n-1} so that the first M are
the multiples of L; these are at pairwise distance at least L in P. We build trees T_0, T_1, ..., where T_m has vertex set
{v_0, ..., v_m}, such that

(a) all degrees in T_m are at most 3; (b) P and T_m have no common edge; (c) P + T_m has no cycle shorter than L.

T_0 is a single vertex. Given T_{m-1}, put v = v_m; no edge of T_{m-1} contains v. We look for w among v_0, ..., v_{m-1} with degree at most 2
in T_{m-1} and distance at least L from v in H = P + T_{m-1}. The degrees of T_{m-1} add up to 2(m-1), so at most 2(m-1)/3 vertices
have degree 3 or more, and more than m/3 of the m candidates have degree at most 2.

* If m < M, every candidate is far enough. Take a walk in H from v to w. If it uses no edge of T_{m-1}, it is a walk in P between two
  different vertices among the first M, so its length is at least L. Otherwise consider its part before the first edge of T_{m-1}: a walk
  in P from v to a vertex x of T_{m-1}. Here x is one of v_0, ..., v_{m-1}, so x is not v and the length is again at least L.
* If m >= M, H has maximum degree at most 2 + 3 = 5, so at most 6^L vertices are at distance at most L from v. There are more than
  m/3 >= 6^L candidates of degree at most 2, so one of them is far enough.

Put T_m = T_{m-1} + vw. It is a tree, and (a) holds. The edge vw is not in P, since the distance was at least L >= 2: (b). A cycle of P + T_m
that is not in H contains vw, and the rest of it is a walk in H from v to w, so it is longer than L: (c).
Then P and T_{n-1} are the two trees. QED

The theorem follows from the two lemmas.

## Remarks

1. Corollary 4 of the paper (maximum degree Delta >= 2 and girth at least 60 Delta - 61 imply zeta(G) = arb(G)) is also false as printed.
   Take the graphs above with L >= 239: their average degree is 4 - 4/n > 3, so Delta is 4 or 5, and zeta > 2 = arb. The proof in the paper
   gives zeta(G) <= ceil((Delta+1)/2), which is larger than arb(G) here. That bound gives zeta(G) <= 3, so zeta(G) = 3 for these graphs.
2. This does not affect Corollary 5 (cubic graphs), nor Conjectures 1 and 2. It remains open here whether arb(G) + 1 colours suffice for
   large girth.

## Lean

`solution.lean` proves `¬ Statement` (Lean 4, Mathlib). The local checker accepted it as `own_arXiv_2303_08771_Conjecture_4_246caa10`; axioms
`propext`, `Classical.choice`, `Quot.sound`. Conventions: k and g are natural numbers, girth is `SimpleGraph.egirth` (infinite for forests),
colourings are maps from the edge set to `Fin k`.

## Numerical check

`verify.py` runs the greedy construction for L = 4, 6, 8 (with smaller M than in the proof), checks with networkx that both trees are spanning,
the girth and the degrees, and confirms zeta > 2 by exhaustion for 45 random small unions of two spanning trees. The proof does not use it.

## Prior art

No refutation of Conjecture 4 was found by web searches and GitHub lookups. Left to Solve treats Theorem 1 only; kolinhuang0427/open-math-results
refutes Conjecture 3 only. Not searched: Zenodo, the Palomar registry, Semantic Scholar and citing papers (unreachable); GitHub issue searches by
content were rate-limited. The journal version was not read, so it may have changed or dropped the conjecture.

## Correction (December 25, 2026): not first

FlareZ123/sniper, problems/strong-arboricity-high-girth/proof.md, 7 December 2026, https://github.com/FlareZ123/sniper/commit/5e0680cc5d7ffaeedfabb30579c250e6a1047a26 , refutes the conjecture for every k and every girth with the same counting argument. Its review notes that graphs of Greenhill, Kim and Wormald (J. Combin. Theory Ser. B 90, 2004, 195-222) already give counterexamples.

Our work was found independently and is checked in Lean, but it is not the first.

## References

* arXiv:2303.08771.
* N. Alon, G. Ding, B. Oporowski, D. Vertigan, *Partitioning into graphs with only small components* (Theorem 5 of the paper, as quoted there).
