# Arxiv/2402.04572/ThomassenChord.lean

## 1. zhan_conjecture: false for k = 2 (already known; Lean disproof accepted)

Formal statement: for a finite graph G, k >= 2, G k-connected (more than k vertices, connected after deleting
fewer than k vertices), x != y, and P an (x,y)-path of maximum length among (x,y)-paths, at least k-1 vertices
of P other than x, y have all their neighbours on P. The statement quantifies over all k >= 2, so a
counterexample with k = 2 refutes it.

**Prior art.** Rong Du and Xingzhi Zhan, "The ST conjecture on longest paths and its revised version",
arXiv:2612.21926 (December 2026), give 2-connected counterexamples of every order n >= 62 and state that the
case k = 2 is false. They pose a revised conjecture for k >= 3. We saw this paper only through search
extracts (arxiv.org is blocked here), not in full, and did not see its adjacency table. The extracts give the
parameters of their order-62 graph (path of 37 vertices, 25 outside vertices, one of degree 3 and 24 of
degree 2, eight outside neighbours at each endpoint). We used those parameters to guide our search.

**The graph used here** (order 62, size 87). It was found by our own SAT search with lazily added clauses
(scratch script cegar2.py, reflection-symmetric, m = 35). Its counts differ from the published one
(16629 x-y paths, 1008 longest, against 16554 and 1072 in the extracts), so it is a different graph with
the same parameters.
Path P = 0,1,...,36, x = 0, y = 36. The outside vertices 37..61 are independent, with neighbourhoods
{1,18,35} {0,2} {0,3} {4,6} {0,5} {0,7} {8,10} {9,27} {11,36} {12,14} {13,36} {15,36} {16,36} {17,19}
{0,20} {0,21} {22,24} {0,23} {0,25} {26,28} {29,36} {30,32} {31,36} {33,36} {34,36}.

Every internal vertex of P has exactly one outside neighbour, so no internal vertex has all its neighbours on P.
The graph is 2-connected, and no (0,36)-path has more than 37 vertices.

**Checks.** (a) networkx, verify62.py: biconnected, all 16629 simple (0,36)-paths enumerated, maximum 37 vertices.
(b) Lean, Zhan.lean, checker PASS id Arxiv_2402_04572_ThomassenChord_21bd91da, mode disproof, axioms propext,
Classical.choice, Quot.sound. The path bound is a depth-first search evaluated by the kernel with a
soundness proof; 2-connectedness uses a certified spanning tree for each deleted vertex.

**What remains open.** The conjecture for each k >= 3. The k = 2 failure does not refute Harvey's or
Thomassen's conjecture: outside vertices of degree 2 are essential in this graph.

## 2. harvey_conjecture, thomassen_chord_conjecture: no progress

No formalization flaw found: IsKConnected is the standard notion, circumference is the supremum of the cycle
lengths of a finite graph, and IsChord is Mathlib's definition. The search extracts describe both as open,
including arXiv:2612.21926 (December 2026).
Known partial results (from extracts): 2-connected cubic graphs (Thomassen), K_{3,3}-minor-free 3-connected
graphs (Birmele, arXiv:0711.2360), graphs of large circumference (Wu and Zhang, arXiv:2511.03422).

Heuristic search for a counterexample to Harvey's conjecture (cegC.py), restricted to a chordless cycle C_n
plus independent outside vertices of degree >= 3, each cycle vertex having exactly one outside neighbour:
the solver found none for n = 8 and 10 to 20 (all exhausted), nor for some rotationally symmetric cases
(n/shift 16/8, 20/10, 24/8, 24/12, 28/14, 30/10, 36/12, 40/10). Larger cases timed out. This is unverified
solver output for a restricted class, not a theorem.
