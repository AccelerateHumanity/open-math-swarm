# Problem 4 of arXiv:2606.02030 (Zelinka's edge-domatic bound): proof

**Source.** "A Domatic Analogue of χ-Bounded Graph Classes and the Gyárfás-Sumner Conjecture", arXiv:2606.02030, Section 8.4, Problem 4.
The bound was claimed by B. Zelinka, *Edge-domatic number of a graph*, Czechoslovak Math. J. 33 (1983), Theorem 1; the 2026 paper explains that his proof is flawed and poses the bound as a problem.

**Statement.** Every finite simple graph G satisfies DOM(L(G)) >= δ(G), where DOM(H) is the maximum number of parts in a partition of V(H) into dominating sets, L(G) is the line graph and δ(G) the minimum degree.

**Verdict.** True. The proof below is complete, and is checked in Lean 4 with Mathlib (`solution.lean`, which also contains a proof of Vizing's theorem).

## Proof

Let d = δ(G). For d = 0 there is nothing to prove, and for d = 1 the one-class partition works. Let d >= 2. It suffices to colour E(G) with d colours so that for every edge uv every colour occurs on an edge at u or at v: then every colour class dominates L(G), and it is nonempty because G has an edge.

**Lemma.** The edges of every simple graph G' can be coloured with d colours so that every vertex v sees at least min(deg_{G'}(v), d-1) colours.

*Proof.* Split every vertex v into pieces, each incident with at most d-1 of the edges at v, one of them (the main piece) with exactly min(deg_{G'}(v), d-1) of them. The new graph is simple and has maximum degree at most d-1, so by Vizing's theorem it has a proper edge colouring with d colours. Give each edge of G' the colour of its copy. The edges at the main piece of v have different colours. ∎

**Construction.** Let I be a maximal independent set of G, and G' = G - I. For v not in I let e(v) be the number of neighbours of v in I; by maximality e(v) >= 1.
Colour the edges of G' by the Lemma. Since deg_{G'}(v) = deg_G(v) - e(v) >= d - e(v) and d - 1 >= d - e(v), every v not in I sees at least d - e(v) colours, so it misses at most e(v) colours.
Colour the e(v) edges from v to I so that all colours missing at v occur among them. These choices do not interfere: I is independent, so each edge meeting I has exactly one end outside I, and that end determines its colour.

Now every vertex outside I sees all d colours. Every edge of G has an end outside I, because I is independent. So every edge has an end at which all d colours occur. ∎

**Where the previous difficulty goes.** Gupta's theorem gives δ-1 edge covers, and δ is not always possible for covers. Here the vertices of I may miss colours; as they are pairwise nonadjacent, this does no harm.

## Verification

- `solution.lean`: accepted by the checker as `own_arXiv_2606_02030_Problem_4_3b82ad16`; axioms used: propext, Classical.choice, Quot.sound. The formal statement uses Mathlib's `SimpleGraph.lineGraph`, `SimpleGraph.minDegree` and `Finpartition`.
- `verify.py`: carries out the construction (a SAT solver supplies the Vizing colouring) and checks the result on 5459 graphs (complete graphs, random graphs, random regular graphs, at most 22 vertices). A sanity check only; the proof does not use it.

## Prior art and what could not be checked

Web searches and the project's lookup (trackers, recent arXiv copy) found no earlier repair of Zelinka's proof. The GitHub search was partly rate-limited; Zenodo, the Palomar registry and Semantic Scholar could not be reached. Zelinka's paper and Gupta's thesis were not opened; what is said about them comes from arXiv:2606.02030. The argument is short, so an earlier appearance elsewhere cannot be excluded.

## References

1. arXiv:2606.02030, Section 8.4, Problem 4.
2. B. Zelinka, Edge-domatic number of a graph, Czechoslovak Math. J. 33 (1983). Cited through [1].
3. R. P. Gupta, Studies in the Theory of Graphs, thesis, Indian Statistical Institute (1967). Cited through [1].
4. V. G. Vizing, On an estimate of the chromatic class of a p-graph (1964). Classical; proved in `solution.lean`.
