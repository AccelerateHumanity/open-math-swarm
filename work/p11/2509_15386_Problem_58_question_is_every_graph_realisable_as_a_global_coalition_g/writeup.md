# Which graphs are global coalition graphs? (arXiv:2509.15386, Problem 58)

**Source.** M. Anholcer, N. Besharati, D. A. Mojdeh, M. R. Samadzadeh, *Global coalitions in graphs*, arXiv:2509.15386v4, Section 7, Problem 58: "Is every graph realisable as a global coalition graph?"

**Definitions** (Definitions 1 and 2 of the paper). Graphs are finite and simple. S is a *global dominating set* of G if it dominates both G and its complement. Disjoint A, B form a *global coalition* if neither is a global dominating set but A ∪ B is. A *gc-partition* of G is a partition of V(G) in which no class is a global dominating set and every class forms a global coalition with another class. GCG(G, π) has the classes of π as vertices, adjacent iff they form a global coalition. The paper assumes |V(G)| ≥ 2.

## Result

**Theorem.** A finite graph H is isomorphic to GCG(G, π) for some finite graph G with at least two vertices and some gc-partition π of G if and only if H has at least two vertices and no isolated vertex.

## What was known, and what is added

- The question as printed has the answer **no** for a trivial reason (isolated vertices). This was **already settled** by others: the-omega-institute/trureturing, issue 23084 (opened 28 October 2026) and `D5/S3/Combinatorics/Graph/Domination/GlobalCoalitionUniversality.lean`, using the edgeless graph on two vertices; then lean4human `L4H-20261210-041124-8210-AnholcerGlobalCoalitionUniversality` (PR 2, merged 10 December 2026), whose proof imports the former. We claim no priority for it.
- The trureturing file states: "No realization claim for all isolate-free targets is asserted". The "if" direction above is what is added here. We found no earlier proof of it.
- The addition is easy, and close to known results. The paper reports that Haynes et al. [19] proved that every graph is an ordinary coalition graph CG(K, ρ). If H has no isolated vertex and at least two vertices, no class of ρ is a dominating singleton (such a class would be isolated), so no class dominates K. In two disjoint copies of K, with each class united with its copy, every class meets both components. So such unions of classes always dominate the complement, and they dominate 2K iff they dominate K. This gives H as a global coalition graph. We have not read [19] itself, only its statement as reported in the paper; the proof below is self-contained and does not use it.

## Proof

**Only if.** G has a vertex, so π has a class A. Each class has a partner different from it, so GCG(G, π) has at least two vertices and none is isolated.

**If.** Let H have vertex set V, |V| ≥ 2, no isolated vertex. Let N be the set of ordered pairs (i, j) in V × V that are not edges of H; the pairs (i, i) belong to N. Let K have vertices v_a (a in V) and w_p (p in N), where

- the v_a form a clique, and the w_p form an independent set;
- w_(i,j) is adjacent to exactly the v_a with a ≠ i and a ≠ j.

For p = (i, j) in N choose f(p) in V different from i and j. This is possible: i has a neighbour l in H, so l ≠ i, and l ≠ j because (i, j) is not an edge. Let G be two disjoint copies of K. The class C_a consists, in both copies, of v_a and all w_p with f(p) = a. The C_a are nonempty and partition V(G).

**Lemma.** For a subset T of V, the union C_T of the C_a with a in T is a global dominating set iff

(*) for every (i, j) in N there is l in T with l ≠ i and l ≠ j.

*Proof.* Suppose C_T dominates G and (i, j) is in N. Take w = w_(i,j) in one copy. If w is in C_T, then l = f(i, j) is in T and works. Otherwise w has a neighbour in C_T; its neighbours are vertices v_l with l ≠ i, j, and v_l in C_T means l in T.

Conversely assume (*). Applied to some (i, i) it shows that T contains an element l. A vertex v_a outside C_T has a ≠ l, so it is adjacent to v_l in its copy. A vertex w_(i,j) is adjacent to v_l in its copy for the l given by (*). So C_T dominates G. Any vertex x is non-adjacent to, and different from, the vertex v_l of the other copy, which lies in C_T, so C_T dominates the complement. ∎

*One class.* T = {a} fails (*) at (a, a). So no class is a global dominating set.

*Two classes.* Let a ≠ b and T = {a, b}. If ab is not an edge of H, (*) fails at (a, b). If ab is an edge and (*) failed at (i, j) in N, then both a and b would lie in {i, j}, so {i, j} = {a, b} would be an edge, a contradiction.

So C_a and C_b form a global coalition iff ab is an edge of H. As H has no isolated vertex, every class has a partner, {C_a} is a gc-partition, and a ↦ C_a is an isomorphism from H to GCG(G, π). ∎

## Verification

- `solution.lean`: the theorem formalised in Lean 4 with Mathlib (definitions, `Statement`, `solution`, and the trivial negative answer `not_every_graph`).
- `check.py`: tests the construction directly from the definitions for all labelled graphs without isolated vertices on 2 to 6 vertices (1, 4, 41, 768 and 27449 graphs). No failure.

## What remains uncertain

Only novelty. Zenodo, the Palomar registry and Semantic Scholar could not be opened, and some GitHub searches were refused by a rate limit. Issue 23084 was seen only as a page summary; the Lean files of both repositories were read in clones.

## References

- arXiv:2509.15386v4 (read).
- [19] T. W. Haynes, J. T. Hedetniemi, S. T. Hedetniemi, A. A. McRae, R. Mohan, *Coalition graphs*, Commun. Comb. Optim. 8 (2023), 423–430 (not read; cited through arXiv:2509.15386).
- arXiv:2301.09979: the analogue for total coalitions and isolate-free graphs (seen only as a search extract).
- github.com/the-omega-institute/trureturing, issue 23084; github.com/lean4human/L4H-20261210-041124-8210-AnholcerGlobalCoalitionUniversality, PR 2.
