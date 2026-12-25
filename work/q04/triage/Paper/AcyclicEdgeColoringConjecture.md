# AcyclicEdgeColoringConjecture.acyclic_edge_coloring_conjecture

## Formal statement
For every finite `V : Type` and `G : SimpleGraph V`, `G.AcyclicEdgeColourable (G.maxDegree + 2)`: there are
subgraphs `c : Fin (Δ+2) → SimpleGraph V` that partition the edges of G, each a matching, such that the union of
any two is acyclic. This is exactly the Fiamčík / Alon-Sudakov-Zaks conjecture. Colour classes may be empty, and
the empty type and edgeless graphs cause no problem, so no formalization flaw was found.

## Status: not settled in the sources reached
* Known: Δ ≤ 3 (classical); Δ = 4 (Basavaraju-Chandran for non-regular graphs, Wang-Shu-Wang arXiv:1209.2471 for
  4-regular graphs; results cited, proofs not checked here). The first open maximum degree is 5.
* General upper bound: 3.142(Δ-1)+1 (Kirousis-Livieratos-Singh, arXiv:2602.14859, Feb 2026).
* A bound Δ+o(Δ) is claimed in arXiv:0803.1455 (Shen, 2008), but the 2026 paper above does not cite it and lists
  3.569(Δ-1) as the previous best bound, so it should not be relied on.
* Graph-Theory-LLM-Proofs and Open Math Agents on GitHub contain partial results and reductions only.

## Computation: no counterexample with at most 11 vertices
Claim (computer-assisted, not formalized in Lean): every graph with at most 11 vertices satisfies the conjecture.

Reduction. With the number of colours fixed, acyclic colourability passes to subgraphs. While two non-adjacent
vertices both have degree < Δ, join them; Δ and the vertex set do not change. So it suffices to treat graphs in
which the vertices of degree < Δ form a clique. If that clique has q vertices, each has degree ≥ q-1, so the total
deficiency is at most q(Δ+1-q) ≤ (Δ+1)²/4. This bounds the number of edges below and makes n = 11 fast.

Method. `nauty-geng` lists the graphs (all of them for n ≤ 10; the ranges above for n = 11, using complements for
Δ ≥ 7). `aec.c` keeps the maximal ones, finds a colouring by randomized backtracking, and then checks it by a separate
routine (properness, and union-find on each pair of colours). Every graph received a verified colouring.

| n | maximal graphs treated |
|---|---|
| 2 to 9 | 2, 3, 5, 8, 16, 31, 89, 322 |
| 10 | 2168 |
| 11 | all; the runs overlap, see out11_*.txt |

Further graphs coloured with Δ+2 colours, no failures: all connected r-regular graphs for (n,r) = (12,3), (12,4),
(12,5), (12,6), (13,4), (14,3), (14,4), (16,3); all complements of r-regular graphs for (n,r) = (12,1), (12,2),
(12,3), (12,4), (13,2), (13,4), (14,1), (14,2), (14,3), (15,2), (16,3).

Checks. The pruned enumeration, run on n = 10, gives the same total as the full enumeration (sanity10.txt).
Uncertain: the result relies on nauty and on this program. No independent second implementation was run. No earlier
published verification of this range was found, but it is easy to do and may well exist.

Files: work/q04/scratch/Paper_AcyclicEdgeColoringConjecture/ (aec.c, run.sh, run11.sh, out*.txt). Compile with
`gcc -O2 -o aec aec.c`.

## Conclusion
No progress on the general statement. The computation is evidence only.
Sources not opened: Zenodo, Palomar registry, Semantic Scholar, erdosproblems/OPG pages; GitHub search was partly rate limited.
