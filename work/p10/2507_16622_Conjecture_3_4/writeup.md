# The largest graphs with mobile general position number two

**Source.** E. Shallcross, J. Tuite, A. Evans, A. Krishnakumar, S. Boshar, *Solution to some conjectures on
mobile position problems*, arXiv:2507.16622v1, Conjecture 3.4.

**Printed statement.** "For n >= 3, T(n,3) is the unique graph with order n, mobile general position number
two and maximum size." T(n,3) is the 3-partite Turán graph; write t(n) = floor(n^2/3) for its size.

**Verdict.** Proved for every n >= 4. For n = 3 the printed statement fails for a trivial reason: T(3,3) = K_3
is occupied completely by three robots, so Mob_gp(K_3) = 3. This is a slip in the printed range.
Statement and proof are formalised in Lean 4 (`solution.lean`), including the remark on n = 3.

**Definitions.** S is in general position if no shortest path of G contains three vertices of S. A legal move
replaces u in S by a neighbour u' not in S, both sets being in general position. S is mobile if some sequence of
legal moves from S makes every vertex occupied at some time. Mob_gp(G) is the largest order of a mobile set.
Moves are reversible, so S is mobile iff every single vertex can be reached from S (Lemma 2.4 of the paper).
Graphs are not assumed connected; vertices in different components lie on no common path.

## 1. Preliminaries

**Disconnected graphs.** If G has an edge and k components, then Mob_gp(G) >= k+1. Take one vertex in every
component and one more vertex in a component with an edge. Every component contains one or two robots, so the set is
in general position, and this stays true when any robot moves along any edge to a free vertex. So each vertex v is
reached by walking a robot of its component to v; if the next vertex of the walk is occupied, continue with the
robot standing there. Hence a graph with an edge has Mob_gp >= 2, and a disconnected one has Mob_gp >= 3.

**Mob_gp(T(n,3)) = 2 for n >= 4.** (Known, from the formula for complete multipartite graphs.) At least 2: above.
Let S be in general position, |S| >= 3. S contains no induced path on three vertices, so any three
vertices of S lie in one part or in three different parts. Suppose u moves to u', in another part, and let x, y be
two other robots. If u, x, y are in one part, then x, u', y is an induced path. If they are in three parts,
then u' is in the part of x, say, and x, y, u' is an induced path. So no move is possible. And S is not V(G), which
contains an induced path on three vertices as n >= 4. So S is not mobile.

## 2. Three robots in a K_4

Let G be connected with Mob_gp(G) = 2, and let W be a K_4 in G. Three robots on three vertices of W can move to any
other three vertices of W. So some vertex v is not reached from W, and v is not reached from any K_4 that has three
vertices in common with W either. Fix v, and let r = d(v,W) >= 1.

Let P = v_0 v_1 ... v_r = v be a shortest path from W to v, v_0 in W. For w in W and i <= r, d(w,v_i) is i or i+1; and
once it is i it stays so. For w != v_0 let j(w) >= 1 be the first i with d(w,v_i) = i (j(w) = r+1 if there is none). A
triple is in general position if none of its three distances is the sum of the other two.

**(A) The values j(w), w in W - v_0, are distinct.** If j(w) = j(w') then d(w,v_i) = d(w',v_i) for all i; robots on
v_0, w, w' can stay in place at w, w' while the first walks along P (distances e, e, 1 with e >= 1), and v is reached.

**(B) If j(w_1) < j(w_2) < j(w_3), then j(w_1) = 1 and j(w_2) = 2 (so r >= 2 and j(w_3) >= 3). Moreover there is a
shortest path P' from W to v that starts at w_2 and agrees with P from v_2 on.**
Let l = j(w_2) >= 2, let R be a shortest path from w_2 to v_l (length l), and q its first vertex after w_2. Then R
followed by P is a shortest path P' from w_2 to v, d(q,v_i) = i-1 for i >= l, and q is not in W.
- If q is adjacent to v_0 and to w_1, then both have value j = 1 for P', against (A).
- Otherwise let w* in {v_0, w_1} be non-adjacent to q; d(w*,v_i) = i for i >= l-1. Put robots on v_0, w_2, w_3 and
  walk the first to v_{l-1} (distances i+1, i+1, 1). Move w_2 -> q. Here d(w_3,q) = 2, because d(w_3,v_l) = l+1;
  d(w_3,v_{l-1}) = l; and delta = d(q,v_{l-1}) is l-1 or l. This is in general position. Move w_3 -> w*. The
  distances are 2, l-1 and delta; this is in general position except if l = 2 and delta = 1. Outside this exception
  the first robot walks on to v (distances i, i-1, 2 with i >= 2), a contradiction.

So l = 2, and P' is the path in the claim. (The argument is a variant of the proof of Theorem 3.3 in the paper.)

So W = {a, b, c, d} with a = v_0, and values j(b) = 1, j(c) = 2, j(d) >= 3 for a suitable naming.

**(C) No x outside W is adjacent to a, b and one of c, d.** Suppose x is, let y in {c,d} be a neighbour of x and z the
other one. W' = {x,a,b,y} is a K_4 that shares three vertices with W, so (A) and (B) hold for W' too.
- d(x,v) >= r. Otherwise x is the only vertex of W' nearest to v, and for a shortest path from x to v the
  vertices a and b both have the maximal value of j, against (A).
- So P is a shortest path from W' to v and j(x) is defined. By (A) for W', j(x) != j(b) = 1. So x is not adjacent to v_1.
- If x is adjacent to z, then {a,x,c,d} is a K_4 sharing three vertices with W in which none of x, c, d has value 1,
  against (B).
- If x is not adjacent to z, put robots on a, y, z; move a -> v_1 (distances 2,2,1), then y -> x (distances 2,2,2), then
  walk the first robot to v (distances to x and z are i or i+1, d(x,z) = 2, i >= 2). This is a contradiction.

**(D) Local lemma.** *v has no neighbour in W, and W has a vertex a' such that no x outside W with at least three
neighbours in W is adjacent to a'.*
The first part is r >= 2. For the second apply (B) to get P' starting at c. For P' the value of d is still >= 3, as P and P'
agree at v_2. So, by (B), one of a, b, say a, has value 1 for P', and the other has value 2. By (C) for P, x is not
adjacent to a, b and one more; by (C) for P', x is not adjacent to c, a and one more. If x is adjacent to a and to
two others, these are {b,c}, {b,d} or {c,d}, all excluded. So a' = a. If it is b that has value 1, then a' = b.

## 3. Counting edges

Call G a *Q-graph* if every K_4 W in G has a vertex a' as in (D). This passes to induced subgraphs. Let G be a Q-graph
with n vertices, W a K_4 in G, m = n-4, and X the set of vertices outside W with at least three neighbours in W, x = |X|.

(i) No outside vertex has four neighbours in W, so those of X are adjacent exactly to W - a'.
(ii) X is independent: if y, z in X are adjacent, then (W - a') + y is a K_4 and z is adjacent to all of it, against (i).
(iii) A vertex y of X has no neighbour in X + a', so deg(y) <= n - (x+1) = m+3-x.
(iv) At most 2m + x edges join W to the rest, and at most 2(m-1) + x if some outside vertex has no neighbour in W.

Also t(k+1) = t(k) + floor((2k+2)/3) and t(m+4) = t(m) + 2m + 3 + floor((2m+8)/3).

**(E) e(G) <= t(n) + 1 for every Q-graph.** Induction on n. Without K_4 this is Turán's theorem. For m = 0, 6 = t(4)+1.
Let m >= 1. If 3x <= 2m-1, then e(G) <= 6 + 2m + x + t(m) + 1 <= t(n) + 1, since x+3 <= (2m+8)/3. If 3x >= 2m,
delete some y in X: e(G) <= m+3-x + t(n-1) + 1 <= t(n) + 1, since 3(m+3-x) <= m+9 <= 2m+8.

**(F) e(G) <= t(n) - 1 if moreover some vertex v outside W has no neighbour in W.** Induction on n; m >= 1. If 3x <= 2m-1, the
first estimate with (E) for G - W and with (iv) gains 2: e(G) <= t(n) - 1. If 3x >= 2m, delete y in X; y is not in W and
y != v, so (F) holds for G - y with the same W and v, and e(G) <= m+3-x + t(n-1) - 1 <= t(n) - 1.

## 4. Conclusion

Let n >= 4 and Mob_gp(G) = 2. If G has no K_4, then e(G) <= t(n) with equality only for T(n,3), by Turán's theorem.
If G has a K_4, then G is connected (Section 1), and by (D) it is a Q-graph with a K_4 W and a vertex without neighbours in
W; so e(G) < t(n) by (F). As Mob_gp(T(n,3)) = 2, T(n,3) is the unique graph of maximum size. QED

## 5. Checks

- **Lean.** `solution.lean` was accepted by the project's checker (Lean 4 with Mathlib), id
  `own_arXiv_2507_16622_Conjecture_3_4_3d4f247c`; axioms used: propext, Classical.choice, Quot.sound. Turán's theorem with
  uniqueness is taken from Mathlib. In the formal statement T(n,3) is `SimpleGraph.turanGraph n 3`, the size is the number
  of edges, and "unique" is up to isomorphism.
- **Computer.** `check.py` (needs networkx) confirms the conjecture for all graphs with 4 to 7 vertices, connected or not.
  It also tests (D) on 2210 K_4's with an unreached vertex in 14128 random connected graphs with 7 to 12 vertices, and
  the strict edge bound whenever all K_4's of the graph are of this kind. No violation. The search was not extended
  beyond the authors' order nine, since the proof made it unnecessary.

## 6. Prior art and what was not searched

No proof or refutation was found by web search or in the GitHub search and the public trackers used by the project.
Zenodo, the Palomar registry and Semantic Scholar's citation lists could not be opened, so novelty is not certain.

## References

1. arXiv:2507.16622, as above.
2. S. Klavžar, A. Krishnakumar, J. Tuite, I. G. Yero, *Traversing a graph in general position*, arXiv:2209.12631 (source of the
   formula for complete multipartite graphs; seen in search extracts only).
3. P. Turán's theorem, in Mathlib: `Mathlib/Combinatorics/SimpleGraph/Extremal/Turan.lean`.
