# Question 4.3 of arXiv:2512.17114 for the Clebsch graph: yes

**Source.** J. Costa, E. Luu, D. R. Wood, J. H. Yip, *Verifying Hadwiger's Conjecture for Examples of Graphs with alpha(G) = 2*, arXiv:2512.17114, Question 4.3: "Let G be the complement of the Clebsch graph, the complement of the Mesner graph, or the complement of the Gewirtz graph. Does any inflation of G satisfy SHC_{alpha=2}?"

**Statement proved (Clebsch case).** Let C be the graph on {0,1}^4 in which two vectors are adjacent iff they differ in exactly one or in all four coordinates, and let H be its complement. For every c : V(C) -> {0,1,2,...}, the inflation G of H (vertex x replaced by a clique of size c(x), cliques of H-adjacent vertices completely joined) has chi(G) pairwise disjoint sets, each a vertex or the two ends of an edge of G, with an edge of G between any two of them.

**Verdict.** Proved, and checked in Lean (`solution.lean`, axioms propext, Classical.choice, Quot.sound only). The Mesner and Gewirtz cases are not settled here.

## Proof

Notation: c(X) is the sum of c over X. A *model* is a family of sets as in the statement. C is triangle-free, 5-regular, and any two distinct non-adjacent vertices have exactly two common neighbours. Two vertices of G in different bags x, y are non-adjacent iff xy is an edge of C.

### Step 1. It suffices to find, in every induced subgraph on n vertices, a model of size at least n/2

This holds for any finite graph G; the paper gets the analogous reduction from a theorem of Gallai. Let h be the largest size of a model of G and N = |V(G)|, so 2h >= N. Let d = 2h - N, and let F be the complement of G plus d universal vertices, so |F| = 2h. Claim: F has a perfect matching. Its h edges then colour G with h colours, since two vertices of G matched in F are non-adjacent in G. So chi(G) <= h, and any chi(G) members of a largest model will do.

If the claim fails, Tutte's theorem gives a set U with more than |U| odd components in F - U. If a universal vertex is outside U, then F - U is connected, so U is empty and |F| is odd, a contradiction. So U contains all universal vertices. Different components K of F - U are completely joined in G, so the union of models of size >= ceil(|K|/2) taken in the components is a model. Its size is at least (|F| - |U| + odd(F - U))/2 > |F|/2 = h, a contradiction.

### Step 2. One step on weights

An induced subgraph of an inflation is an inflation, so consider any weights c with total n and use induction on n. It is enough to find one of the following.

(a) A set independent in C (a clique of H) with weight at least n/2. The vertices in it, taken as singletons, are the model.

(b) A non-empty *connected dominating matching* M of G: any two edges of M are joined by an edge, and every vertex outside M is adjacent to an end of every edge of M. Remove V(M), take a model of size >= (n - 2|M|)/2 of the rest, and add the edges of M.

An edge between the bags of x and y (distinct, non-adjacent in C) fails to dominate exactly the bags of the two common neighbours of x and y in C. So for (b) those bags must be used up completely by M.

### Step 3. The lightest 5-cycle

Let S = s_1...s_5 be a 5-cycle of C with c(S) minimum, indices mod 5. Let t_i be the common neighbour of s_{i-1} and s_{i+1} other than s_i.

* t_i is not in S, because the only common neighbour of s_{i-1} and s_{i+1} in the induced 5-cycle S is s_i.
* Replacing s_i by t_i gives another 5-cycle, so c(s_i) <= c(t_i) by minimality.
* The t_i are distinct. If t_i = t_{i+1}, this vertex is adjacent to both s_i and s_{i+1}, a triangle. If t_i = t_{i+2}, it is adjacent to both s_{i-1} and s_{i+3} = s_{i-2}, again a triangle.
* The common neighbours of s_i and t_i are exactly s_{i-1} and s_{i+1}.

Let M consist, for each i, of c(s_i) disjoint edges between the bags of s_i and t_i. This uses up all bags of S, so M dominates everything outside it. Two edges of types s_i t_i and s_j t_j are joined: otherwise t_j would be a common neighbour of s_i and t_i, hence in S. So if c(S) > 0, case (b) holds.

### Step 4. Weights vanishing on a 5-cycle

Now c(S) = 0. All 5-cycles of C are equivalent under automorphisms, so take S = {0, 1, 3, 7, 15}, writing vectors as 4-bit integers. The support lies in the other eleven vertices.

*Short route, relying on the literature.* The paper states (Section 3) that Plummer, Stiebitz and Toft proved SHC_{n/2} for every inflation of a graph on at most 11 vertices with alpha = 2. That gives the model of size n/2 needed here. We did not open that source.

*Self-contained route, used in the Lean proof.* Step 2 (a) or (b) is verified by an explicit decision tree. The reflections of S act on the vertices 4, 6, 9, 12, 13, so we may assume c(4) is the largest of these five weights and c(12) <= c(6). The tree then splits on signs of integer linear forms in the eleven weights. It has 310 leaves. Each leaf gives either an independent set of C with at least half of the weight, or a connected dominating matching whose multiplicities are linear forms in the weights. Every inequality needed at a leaf comes with an integer Farkas certificate from the splits above it. The tree is `Swarm.tree` in `solution.lean`; the checker `Swarm.check` is proved sound (`check_sound`) and evaluated by the Lean kernel (`check_tree`).

Steps 2-4 give the hypothesis of Step 1. QED

## Verification

* `solution.lean`: the full statement and proof, accepted by the checker as id `own_arXiv_2512_17114_Question_4_3_Clebsch_df954181`. No `native_decide`; `decide +kernel` is used for finite checks.
* `ltree.py` generated the tree (saved in `ltree1.json`) by floating-point linear programming. `emit.py` computed the Farkas certificates, checked them in integer arithmetic and wrote the Lean data. The numerical part of the search is not trusted: Lean rechecks every certificate.
* `hall.py` is a separate search with the SMT solver Z3 over all real weights. It returned "unsat" after 9 certificate types, which indicates the stronger statement that every connected, non-complete inflation of the complement of the Clebsch graph has a connected dominating matching (CDM). This stronger statement rests on Z3 and our script only; it is not in the Lean proof.

## Remark on the Gewirtz graph

Step 3 uses only that the graph is triangle-free with exactly two common neighbours for each non-adjacent pair. The Gewirtz graph, strongly regular with parameters (56,10,0,2), has this property too. So every inflation of its complement in which no 5-cycle of the Gewirtz graph has weight zero, in particular every inflation with all c(x) > 0, has a non-empty connected dominating matching. This does not answer the question for Gewirtz: the induction reaches weights vanishing on a 5-cycle, and those are not treated. The remark is proved by hand above and is not in the Lean file.

## What remains uncertain

* Priority: we found no earlier solution, but Zenodo, Semantic Scholar and the Palomar registry could not be reached. Web searches gave extracts only.
* The Mesner and Gewirtz cases remain open as far as we know.

## References

* arXiv:2512.17114 (read in the relevant parts).
* M. D. Plummer, M. Stiebitz, B. Toft, *On a special case of Hadwiger's conjecture* (cited through arXiv:2512.17114, not opened).
* Tutte's theorem as in Mathlib, `SimpleGraph.tutte`.
