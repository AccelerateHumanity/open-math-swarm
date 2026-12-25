# Conjecture 32 of "Cops and robbers pebbling in graphs": the high-girth case

**Source.** arXiv:2301.00434 (v5), Conjecture 32: "Every graph G on n vertices satisfies pi^c(G) <= 2n/3 + o(n)."
The paper restricts to connected graphs with at least two vertices (Section 1.1.3); without connectivity n/2 copies of K_2 need n cops.

**Verdict: partial.** The conjecture is not settled here. Proved: it holds, with an explicit error term, for connected
graphs whose girth tends to infinity, and for connected graphs of bounded degree with o(n) short cycles.

**Conventions.** A cop turn is a positive number of simultaneous pebbling steps, each cop taking part in at most one step
(two cops leave u, one arrives at a neighbour). Then the robber moves to a neighbour or stays. A robber on a cop's vertex is caught.

## Theorem

Let G be a graph on n vertices, X a subset of V(G), H = G - X, and let k(H) be the number of components of H.
Let h >= 1 be an integer such that H has no cycle of length less than 8h-6. Then

    pi^c(G) <= 2n/3 + |X|/3 + (2/3)(k(H) + n/h).

**Corollary 1.** If G is connected with finite girth g >= 10, take X empty and h = floor((g+6)/8):
pi^c(G) <= 2n/3 + (2/3)(1 + n/h) = 2n/3 + O(1 + n/g). So Conjecture 32 holds for every family of connected graphs with girth tending to infinity.
(For acyclic G the paper has ceil(2n/3).)

**Corollary 2.** Let G be connected with maximum degree D >= 1 and at most s cycles of length < 8h-6. Then
pi^c(G) <= 2n/3 + D s + (2/3)(1 + n/h). So Conjecture 32 holds for bounded-degree connected graphs in which, for each fixed l,
the number of cycles of length at most l is o(n). Degrees 1 and 2 are allowed.
*Proof.* Let X contain one vertex of each such cycle, |X| <= s. Deleting a vertex raises the number of components by at most D-1, so k(H) <= 1+s(D-1),
and s/3 + (2/3)s(D-1) <= Ds. (If H is empty, pi^c(G) <= n = |X| <= s, which is below the bound.) QED

The constant 2/3 is best possible in both corollaries, by cycles (Theorem 18 of the paper).

## Proof

For h = 1 the bound is at least n, and one cop on each vertex wins. Let h >= 2 and r = 2h-2. Then H has no cycle of length <= 4r+1 = 8h-7.

**Step 1: cells.** Choose a rooted spanning tree in each component of H. For j in {0,...,h-1} let D_j be the set of non-root vertices of depth = j mod h.
These sets are disjoint, so some |D_j| <= n/h. Delete, for each v in D_j, the edge from v to its parent.
This leaves at most k(H) + n/h trees ("cells") T_1,...,T_q partitioning V(H). Each has a top vertex, and every other vertex of the cell is at most h-1 below it.
So each cell has diameter at most r.

**Step 2: placement.** By the theorem pi^*(T) <= ceil(2|T|/3) (Result 11 of the paper, due to Bunde et al.) put at most ceil(2|T_i|/3) <= (2|T_i|+2)/3
cops on T_i so that every vertex of T_i can be reached by pebbling steps inside T_i. Put one cop on each vertex of X; these never move.
The total is at most |X| + 2(n-|X|)/3 + (2/3)(k(H)+n/h), the claimed bound.

**Step 3: pebbling to a root.** For a tree B, a configuration C, a vertex z and s >= 0, root B at z and define for u at distance at most s from z

    A(u) = C(u) + sum over children c of u at distance <= s from z of floor(A(c)/2).

Call z *s-solvable* in (B,C) if A(z) >= 1.

*Claim 1.* If z in T_i is reachable by pebbling in T_i, the value A(z) computed in T_i with s = r is at least 1.
Proof. As diam T_i <= r there is no truncation. Take any sequence of steps in T_i. For a non-root c let x_c, y_c be the numbers of steps from c to its parent and from the parent to c.
Then x_c <= floor((A(c)+y_c)/2), by induction from the leaves up: the cops that ever arrive at c or start there, minus those spent downward, number at most
C(c) + y_c + sum_{children d}(x_d - 2y_d) <= C(c) + y_c + sum_d floor(A(d)/2) = A(c) + y_c,
since floor((a+y)/2) - 2y <= floor(a/2) for integers a, y >= 0. The same count at the root z shows at most A(z) cops can end on z. QED

**Step 4: the local tree.** The robber must start at some v_0 in H not occupied by a cop. While he is not caught he stays in H, since X is occupied.
Let B be the subgraph of H induced by the vertices at H-distance at most 2r from v_0. B is a tree: a breadth-first tree from v_0 spans it, and
an extra edge would close a cycle of length at most 4r+1. Let B_r be the set of vertices at distance at most r from v_0.
A path of H of length at most r starting in B_r lies in B, so it is the unique path of B between its ends.

*Initially every z in B_r is r-solvable in B.* Let z be in T_i. All of T_i is within distance r of z along paths of T_i, so T_i is a subtree of B.
The value A(z) in B is at least the value in T_i, which is at least 1 by Claim 1.

**Strategy.** With the robber at v, every vertex u of B other than v sends floor(C(u)/2) cops one step along B toward v, simultaneously. Cops outside B do not move.

**Step 5: invariant.** Call z in B_r *free* (for the robber at v and configuration C) if no vertex of the path of B from v to z, both ends included, carries a cop.
That path lies in B_r when v does. Claim: after t rounds (a cop turn and a robber move each), if the robber at v_t is not caught, then

    (I_t) every free z in B_r is (r-t)-solvable in B.

(I_0) was just shown. The robber is within distance t of v_0 after t rounds, so he is in B_r for t <= r.

Suppose (I_t) holds, t < r, s = r-t >= 1, the robber at v = v_t is uncaught, and C is the configuration. The strategy makes at least one step:
v itself is free, so A(v) >= 1 while C(v) = 0, which forces some vertex of B to have at least 2 cops. Let C' be the configuration after the cop turn, and suppose C'(v) = 0.
Let z in B_r be free for (v, C'), with path v = q_0, q_1, ..., q_m = z.

(a) *z is free for (v, C).* C(v) = 0. If C(q_j) >= 1 for some j >= 1 then either C(q_j) is odd and a cop stays at q_j,
or it is even and at least one cop arrives at q_(j-1). In both cases C' has a cop on the path, a contradiction.

(b) *Every step made goes toward z.* By (a) no cop leaves a vertex of the path. A vertex u off the path hangs from some q_i, and its first edge toward v is also its first edge toward z.

(c) *z is (s-1)-solvable for C'.* Root B at z. By (a) and (I_t), A(z) >= 1, computed for C with depth bound s. Let A' be computed for C' with depth bound s-1.
By (b), C'(u) = C(u) - 2 floor(C(u)/2) + sum_{children c} floor(C(c)/2). For u of depth at most s-1,

    A'(u) >= A(u) - 2 floor(C(u)/2).

At depth s-1 the children c have depth s and A(c) = C(c), so the inequality is the formula for C'(u). At smaller depth, by induction,
A'(u) = C'(u) + sum_c floor(A'(c)/2) >= C(u) - 2 floor(C(u)/2) + sum_c [ floor(C(c)/2) + floor(A(c)/2) - floor(C(c)/2) ] = A(u) - 2 floor(C(u)/2).
At u = z we have C(z) = 0, so A'(z) >= A(z) >= 1.

Now the robber goes to v' in N[v] with C'(v') = 0 (otherwise he is caught). If z is free for (v', C') then it is free for (v, C'),
because the path from v to z in the tree B is contained in the path from v' to z together with v, and C'(v) = 0. So z is (s-1)-solvable by (c), which is (I_(t+1)).

**Step 6: end.** If the robber were uncaught after r rounds, (I_r) for z = v_r would say v_r is 0-solvable, i.e. C(v_r) >= 1, a contradiction. So he is caught within r rounds. QED

## Remarks

* For minimum degree at least 3 the conjecture follows from Corollary 6 of the paper (pi^c <= gamma_R) and the bound gamma_R <= 2n/3 of Liu and Chang.
  That bound was seen only in search extracts, not in the original. Similarly, the extracts credit them with gamma_R <= max(ceil(2n/3), 23n/34) for 2-connected graphs.
* **What is open.** Graphs with vertices of degree 1 or 2 and linearly many short cycles, for example many 5-cycles attached along an arbitrary base graph.
  The invariant uses that the graph near the robber is a tree. With short cycles near him, a cop step toward one position may be wasted for another.

## Computation (checks only; the proof does not use it)

* `small_graphs.cpp` (input from nauty `geng -c`): pi^c(G) <= ceil(2n/3) for all connected graphs with 2 <= n <= 10 (11,716,571 graphs at n = 10),
  and for connected graphs with n = 11 and at most 13 edges (44,725) and n = 12 and at most 13 edges (34,485).
  The Roman bound suffices except for 1, 1, 0 and 53 graphs at n = 9, 10, 11 and 12; for those an exhaustive game search finds a winning placement.
  So no small counterexample to the stronger bound ceil(2n/3) exists in this range.
* `strategy_test.py`: 375 random graphs with cycles and girth at least 8h-6 (h = 2, 3), cells and placement as in Steps 1 and 2,
  the strategy of Step 4 played against every line of play of the robber. The cops always won within r rounds.

## Prior art

Searched GitHub (partly rate-limited), a local copy of public trackers, and the web; no proof or counterexample of Conjecture 32 and no statement of the theorem above was found.
One tracker lists the paper as "proof, outcome known". That entry (repository lefttosolve2/open-math-agents, `statements/arxiv-2301.00434.lean`, read in full with its proof)
formalizes only the paper's own dominating-set bound, not Conjecture 32.
Zenodo, the Palomar registry and Semantic Scholar could not be reached.

## References

1. Cops and robbers pebbling in graphs, arXiv:2301.00434v5 (Result 11, Corollary 6, Theorems 4, 5, 14, 15, 18, Conjecture 32).
2. D. Bunde, E. Chambers, D. Cranston, K. Milans, D. West, Pebbling and optimal pebbling in graphs, J. Graph Theory 57 (2008) 215-238 (used as quoted in Result 11 of [1]; original not read).
3. C.-H. Liu, G. J. Chang, Upper bounds on Roman domination numbers of graphs, Discrete Math. (2012) (extract only).
4. C.-H. Liu, G. J. Chang, Roman domination on 2-connected graphs, SIAM J. Discrete Math. 26 (2012) 193-205 (extract only).
