# Conjecture 1.2 of arXiv:2606.27131 is false (odd order)

**Source.** L. Chen, S. Shan, *A characterization of edge-chromatic 3-critical graphs*, arXiv:2606.27131v2, Conjecture 1.2.

**Statement.** Let G be a nontrivial 3-critical graph that is not obtained from smaller 3-critical graphs by a
vertex-blowup, a Hajós-join, or a Meredith-type extension. If |V(G)| is odd, then G is obtained from a snark by
deleting exactly one vertex; if |V(G)| is even, then G is obtained from a snark by deleting exactly two independent
edges. (Definitions as in the paper; a snark is a cubic class 2 graph without triangles that is cyclically
4-edge-connected.)

**Verdict.** Disproved. The odd-order part fails at order 25, the first odd order after the authors' census
(13 to 24). The proof is checked in Lean (`solution.lean`, theorem `Swarm.solution : ¬ Statement`; accepted as
`own_arXiv_2606_27131_Conjecture_1_2_27d75128`). The even-order part is **not** settled here.

## The graph

X has vertices 0,...,24 and the 35 edges

    0-1 2-3 4-5 6-7 7-8 9-0 10-11 10-4 9-12 3-13 14-8 15-11 16-17 0-16 3-16 18-1 4-19 17-15
    12-14 20-17 2-15 12-6 1-2 13-20 5-21 22-14 21-23 10-23 13-22 6-24 19-18 5-20 24-22 11-7 23-18

Its girth is 5. The vertices 8, 9, 19, 21, 24 have degree 2, the other twenty have degree 3.
(In `solution.lean` the vertices are renumbered; `gen.py` does this.)

## Proof

1. *X is 3-critical.* It is connected with maximum degree 3. An exhaustive search shows that it has no proper
   3-edge-colouring; it has one with 4 colours; and for each of the 35 edges e there is an explicit proper
   3-edge-colouring of X - e. Each X - e has a vertex of degree 3, so its chromatic index is exactly 3.
2. *X is nontrivial.* Let H be a subgraph. If H misses an edge e, then the colouring of X - e splits E(H) into three
   matchings, each with at most floor(|V(H)|/2) edges, so H is not overfull. If H has all 35 edges, it has all 25
   vertices, and 35 <= 3*12.
3. *Small cuts.* An exhaustive search over vertex sets S, pruned by the number of boundary edges, gives:
   (i) if at most 2 edges leave S, then |S| <= 1 or |S| >= 24;
   (ii) if at most 3 edges leave S and S contains no vertex of degree 2 of X, then |S| <= 1.
4. *No vertex-blowup.* A vertex-blowup contains a triangle, X does not.
5. *No Hajós-join.* Suppose X is the Hajós-join of 3-critical graphs G1, G2 at u1v1, u2v2, with identified vertex u.
   Then deg(u1) - 1 + deg(u2) - 1 = deg_X(u) <= 3, so one of u1, u2, say u1, has degree at most 2. The set
   V(G1) \ {u1} is left by the edge v1v2 and by at most deg(u1) - 1 <= 1 edges to u, so by at most 2 edges. (If it is
   u2 that has degree at most 2, use V(G2) \ {u2}.) A 3-critical graph has a vertex of degree 3, hence at least 4
   vertices, so this set and its complement both have at least 3 vertices, contradicting (i).
6. *No Meredith-type extension.* In an extension through H the set V(H) is left by exactly 3 edges, has at least 3
   vertices, and all its vertices have degree 3 in the extension. This contradicts (ii). (Nothing is assumed about the
   chromatic index of H, so the extensions through class 1 graphs of Theorem 1.1(c) are covered too.)
7. *X is not a snark minus a vertex.* A cubic graph minus one vertex has exactly three vertices of degree 2; X has
   five. As |V(X)| = 25 is odd, the conjecture fails. QED

The exhaustive searches of steps 1 and 3 are small (about 12,000 and 2,000 nodes) and are run inside the Lean kernel by
programs proved correct in the file; no `native_decide`. Axioms used: propext, Classical.choice, Quot.sound.

## Consistency with Theorem 1.1, and more examples

X falls under case (d) of Theorem 1.1, which is not affected. For example, adding the edge 21-24 and a new vertex
joined to 8, 9, 19 gives a snark of order 26, so X is this snark minus one vertex and one independent edge (`verify.py`).

Seven vertices of degree 2 also occur (checked by `verify.py`, not in Lean), for this graph of order 33 with 46 edges,
again a counterexample; it is a snark of order 34 minus one vertex and two independent edges:

    0-1 2-3 4-5 6-2 7-8 7-6 4-9 10-11 12-0 13-8 14-15 16-17 18-19 20-7 21-14 22-23 24-1 25-2 13-19 18-15 26-21 16-26 27-25
    17-23 28-24 19-10 29-28 17-5 30-16 11-15 3-22 0-20 22-18 3-11 20-28 23-10 31-25 8-27 30-24 32-13 12-29 9-14 31-30 26-4 12-9 31-32

The graphs came from a random search: dot products of Petersen and flower snarks, then random deletion of edges down to
a critical subgraph.

## What remains open or uncertain

- The even-order part. A search biased towards even order (`even_search.cpp`, orders up to 36, about 43,000 critical
  graphs) met no critical graph of even order at all, so it says nothing about that part.
- Whether the number of degree-2 vertices is unbounded among such graphs. The examples suggest it (3, 5, 7 at orders
  17, 25, 33), but this is not proved.
- Whether X is the only counterexample of order 25. By the authors' census there is none of order at most 24.
- Conjecture 1.3 of the paper was not examined. The paper uses Conjecture 1.2 to reduce it to the even case, and that
  deduction loses its hypothesis.
- Prior art: GitHub, the web and the authors' data repository (last commit 26 October 2026, order-25 census incomplete)
  show no earlier counterexample. Zenodo and the Palomar registry were searched later (see the note at the end).

## Files

`solution.lean` (proof), `verify.py` (independent check with a SAT solver and networkx), `gen.py`, `order.py`, `mk.py`,
`template.lean`, `gen.out` (how the Lean file was produced), `even_search.cpp` (random search).

## Added after a final review (December 25, 2026)

- The conjecture has a further sentence: by Theorem 1.1 it is equivalent to G having exactly three vertices of degree 2 if |V(G)| is odd, and
  exactly four if it is even. X has 25 vertices and five of degree 2, so that form fails as well.
- "First odd order after the census" relies on the authors' census up to order 24, which we did not repeat. The authors were already running an
  order-25 census in October 2026, which would have to list X, so they may know this graph. We found nothing public that says so.
- The paper's main theorem (1.1) is not affected and allows exactly this kind of graph. Nothing here contradicts Conjecture 1.3.
- Related work that should be cited: I. Allie, *3-critical subgraphs of snarks* (arXiv:2201.07528) and *Reducible 3-critical graphs*
  (RAIRO Oper. Res. 57, 2023, 2521-2526; seen in abstract only).
- Zenodo, DataCite and the Palomar registry have now been searched too, with nothing found. No outside expert has reviewed this.

## Correction (December 25, 2026): follows from known results

A graph in S. Grünewald, E. Steffen, 'Cyclically 5-edge connected non-bicritical critical snarks', Discuss. Math. Graph Theory 19 (1999), 5-11, Theorem 2.2, https://doi.org/10.7151/dmgt.1081 , also breaks the conjecture (63 points, nine of degree 2; that it is 3-critical is our own computation). The 1999 paper does not say so, and the conjecture dates from 2026. Our example has 25 points.

Our file is a Lean-checked proof of this, not a new result in substance.

## References

- L. Chen, S. Shan, arXiv:2606.27131v2. Data: github.com/chenle02/edge-3-critical-graphs-data.
- S. Fiorini, R. J. Wilson, *Edge-colourings of graphs*, 1977 (cited there for the Hajós-join decomposition).
