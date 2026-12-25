# A non-bipartite minor-minimal 4-connected non-hamiltonian graph on 11 vertices

**Source.** On-Hei Solomon Lo, *On minors of non-hamiltonian graphs*, arXiv:2506.20087v1, Introduction, paragraph after Conjecture 1.3:
"it is tempting to conjecture that every minor-minimal 4-connected non-hamiltonian graph G has an odd number of vertices and is bipartite, with one part consisting of (|V(G)|+1)/2 vertices of degree 4."
The paper defines a minor-minimal k-connected non-hamiltonian graph as a k-connected non-hamiltonian graph that contains no other such graph as a minor. Graphs are finite and simple.

**Verdict.** False. The counterexample has 11 vertices and 25 edges. The disproof is accepted by the Lean checker (`solution.lean`, axioms propext, Classical.choice, Quot.sound).

## The graph G

Vertices p0,p1,p2,p3, s0,...,s5, t. Take K_{4,6} with parts {p0,...,p3} and {s0,...,s5}, delete the three edges p0s0, p1s1, p2s2, and join t to s0, s1, s2 and p3. This gives 24 - 3 + 4 = 25 edges. All s_i and t have degree 4; p0, p1, p2 have degree 5 and p3 has degree 7. The triangle t p3 s0 shows that G is not bipartite. (In the Lean file p_i = i, t = 4, s_i = 5+i.)

**Theorem.** (a) G is 4-connected and non-hamiltonian. (b) G has no minor that is 4-connected, bipartite, of odd order n' and with a part of (n'+1)/2 vertices of degree 4. Hence the conjecture is false.

*Why (a) and (b) suffice.* G has finitely many minors, so among its 4-connected non-hamiltonian minors (G is one) there is a minor-minimal one, M. By (b), M does not have the conjectured form. (In fact M = G, see below.)

### (a)
*Non-hamiltonian.* Deleting the 5 vertices p0,p1,p2,p3,t leaves 6 isolated vertices, because the s_i are pairwise non-adjacent.

*4-connected.* Delete a set X of at most 3 vertices. Some p remains.
- Suppose one of s3,s4,s5 remains. It is adjacent to all remaining p's, so these lie in one component C, which also contains the remaining ones of s3,s4,s5. A remaining s_i (i<3) is adjacent to the three p's other than p_i, so it lies in C unless X is exactly those three. In that case p_i, t and the other two of s0,s1,s2 remain, and with j<3, j≠i, the path s_i t s_j p_i puts s_i in C. If t remains, one of its neighbours s0,s1,s2,p3 remains, and that neighbour lies in C.
- Otherwise X = {s3,s4,s5}. Then p3 is adjacent to s0,s1,s2,t, and p0~s1, p1~s0, p2~s0, so the rest is connected.

### (b)
Let M be a minor of the forbidden form, with order n', parts S (|S| = (n'+1)/2, all degrees 4) and T (|T| = (n'-1)/2). A vertex of S has 4 neighbours in T, so n' >= 9. Also n' <= 11 and n' is odd, so n' is 9 or 11.

*n' = 11.* M is a spanning subgraph of G with minimum degree at least 4 (it is 4-connected). The vertices t and s0 have degree 4 in G, so all their edges are in M. So M contains the triangle t p3 s0 and is not bipartite, a contradiction.

*n' = 9.* Here |S| = 5, |T| = 4, and every vertex of S is adjacent to all of T, so M = K_{4,5}. Consider the 9 disjoint connected branch sets in G: five S-sets and four T-sets, every S-set adjacent to every T-set. Write P = {p0,...,p3}. Since the s_i are independent, a branch set that avoids P and t is a single vertex s_i.

A T-set that avoids P contains t: otherwise it is some {s_i}, and the five disjoint S-sets would each contain one of the four neighbours of s_i.

Case 1: some T-set A avoids P. Then t is in A, and A is contained in {t,s0,...,s5}. Each of the other three T-sets meets P, since it does not contain t. An S-set that avoids P does not contain t, so it is a single s_i; it is adjacent to A and the s's are independent, so s_i is adjacent to t and i<=2. So all 8 branch sets other than A meet the 7-element set P ∪ {s0,s1,s2}, a contradiction.

Case 2: every T-set meets P. Then each T-set contains exactly one p, and the S-sets avoid P. Suppose {s_i}, i<=2, is an S-set. Its neighbours are t and the three p's other than p_i, so the T-set containing p_i, which contains no other p, must contain t. In particular t is then in a T-set. Among the five S-sets, at most four contain one of t,s3,s4,s5, so some S-set is {s_i} with i<=2. So t is in the T-set of p_i and in no S-set. Then at most three S-sets meet {s3,s4,s5}, so there are at least two S-sets {s_i}, {s_j} with i≠j<=2. The T-set containing t then contains both p_i and p_j, a contradiction. ∎

## G is itself minor-minimal (computer check)

`verify.py` (plain Python, under a second) recomputes (a), then lists every contraction of G to 10 and 9 vertices and all 4-connected spanning subgraphs of these, and finds that all are hamiltonian. No proper spanning subgraph of G is 4-connected, since every edge has an end of degree 4. A 4-connected graph on at most 8 vertices is hamiltonian by Dirac's theorem. Every 4-connected minor of G is a spanning subgraph of a contraction, as unused vertices can be absorbed into branch sets. So G is minor-minimal, of odd order, and not bipartite. The disproof above and the Lean proof do not depend on this computation.

## How it was found, and what is not claimed

`gen1.cpp` (with `core.h`) generates random 4-connected graphs with a vertex set T whose deletion leaves more than |T| components, reduces them by deletions and contractions, and tests the results for a minor of the conjectured form by going through all contractions. It reported many graphs on 11 and 13 vertices without such a minor (counted up to labelling in each run only, so not a classification). These further graphs were not verified independently.

What fails in the counterexample is bipartiteness. Whether every minor-minimal 4-connected non-hamiltonian graph has odd order, or has a set T whose deletion leaves |T|+1 components, is not settled here.

Prior art: the lookup script and web searches gave no earlier counterexample. Zenodo, Semantic Scholar and the Palomar registry could not be opened, and part of the GitHub issue search was rate-limited.

## References
- O.-H. S. Lo, On minors of non-hamiltonian graphs, arXiv:2506.20087 (introduction read).
- O.-H. S. Lo, A characterization of graphs with no K_{3,4} minor, arXiv:2603.27973 (search extract only).
