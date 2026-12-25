# Grünbaum's conjecture on longest cycles and paths (Arxiv/2602.19669/GrunbaumConjecture.lean)

Verdict: no progress on either statement. No resolution was found in the sources that could be reached.

## Formal statements
- `Arxiv.«2602.19669».grunbaum_cycles`: for 2 ≤ k < n and every simple graph G on Fin n, it is false that every (n-k)-set is the vertex set of a cycle of G and every cycle has length ≤ n-k.
- `Arxiv.«2602.19669».grunbaum_paths`: the same with paths (order = length + 1), assuming also 2 ≤ n-k.

## Fidelity
No flaw found; both match the informal conjecture.
- `k < n`, so the subtraction never truncates to 0. An (n-k)-set always exists.
- Cycles, n-k ≤ 2: a cycle has at least 3 vertices, so the first condition fails and the statement holds.
- Paths, n-k = 2: every pair is adjacent, so G is complete on n ≥ 4 vertices and has a path on 4 vertices. The statement holds.
- Paths, n-k = 1 is excluded by hypothesis; the edgeless graph would be a counterexample there.

## Prior art
Issue 9895 and PR 9896 of formal-conjectures only add the statement. Search extracts of arXiv 2602.19669 (Kashima, Ozeki, Zhang) give emptiness for n < k²+2k+3 (cycles) and n < k²+2k+2 (paths), and call the conjecture open. The paper itself could not be opened. Zamfirescu, "On a conjecture of Grünbaum on longest cycles", was seen only as a title and catalogue extract.
Not reachable: arXiv, Zenodo, Palomar registry, Semantic Scholar; the body of 1337isnot1337/solved-conjectures issue 156 (a search hit) was not read.

## Computation (negative)
`scratch/Arxiv_2602_19669_GrunbaumConjecture/search.cpp`, output in `out.txt`.
Graphs invariant under Z_m with t free orbits and f fixed points; the circumference and the longest path order come from a subset DP, and all sets of that size are tested, so every k ≥ 2 is covered at once. Graphs of minimum degree < 3 are skipped: in a counterexample a vertex of degree ≤ k could be isolated by deleting its neighbours.

No counterexample occurred. Completed enumerations (all labelled voltage assignments), as (m,t,f):
(5,2,0) (3,3,1) (3,3,2) (3,4,0) (4,2,2) (4,3,0) (4,3,1) (5,2,1) (5,2,2) (5,2,3) (6,2,0) (6,2,1) (6,2,2) (7,2,0) (7,2,1) (7,2,2) (8,2,0) (8,2,1) (9,2,0) (9,1,3) (11,1,3).
Lines of `out.txt` marked "exhaustive" whose done count is below the total ((5,3,0), (6,2,3), (7,2,3), (8,2,2)) hit the time limit and are partial; lines marked "random" are samples.

Control: the program finds hypohamiltonian graphs (k = 1) at order 10, the order of the Petersen graph. The k ≥ 2 branch has no positive control, since no example is known.

This is weak evidence: only small orders (≤ 18) with a cyclic symmetry of this form, and many of these orders are already excluded for k ≥ 3 by the published bound.
