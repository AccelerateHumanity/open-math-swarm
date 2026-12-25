# Conjecture 9.2 of Lo, Patel and Yıldız on edge-disjoint cycle covers of digraphs is false

**Source.** A. Lo, V. Patel, M. A. Yıldız, *Cycle Partitions in Dense Regular Digraphs and Oriented
Graphs*, arXiv:2309.11677v3 (24 January 2025), Conjecture 9.2.

**Statement.** Let k ∈ N with k ≥ 2. If G is a digraph on n vertices with minimum semi-degree at least
n/k, then V(G) can be covered by k − 1 edge-disjoint cycles.

Conventions (Section 2 of the paper): the minimum semi-degree is the minimum over all in- and
outdegrees. A directed cycle has distinct vertices v_1, …, v_l and arcs v_1v_2, …, v_{l−1}v_l, v_lv_1.
Digraphs have no loops, so cycles have length at least 2.

**Verdict.** False for every k ≥ 3. For k = 2 it is Ghouila-Houri's theorem. The counterexample is very
simple. It uses only that a digraph with large minimum semi-degree need not be strongly connected. Assuming
strong connectivity, or strong c-connectivity for any fixed c, does not repair the statement
(Theorem 2).

## 1. The counterexample

**Theorem 1.** There is a digraph on 9 vertices with minimum semi-degree 3 whose vertex set is not covered
by any family of cycles. Hence the conjecture fails for every k ≥ 3.

*Proof.* Take disjoint complete digraphs A and B on 4 vertices each and one further vertex v. Add all arcs
from A to v and all arcs from v to B. The vertices of A have indegree 3 and outdegree 4, those of B have
indegree 4 and outdegree 3, and v has in- and outdegree 4. So the minimum semi-degree is 3 = 9/3 ≥ 9/k for
every k ≥ 3. A walk that leaves v enters B, and no arc leaves B. So v lies on no cycle. ∎

With |A| = |B| = m + 1 for any m ≥ 3 the same argument gives examples with n = 2m + 3 arbitrarily large.

## 2. Strong connectivity does not help

For integers m ≥ c ≥ 0 and t ≥ 1 let G(m,c,t) consist of

* disjoint complete digraphs A and B on m + 1 vertices each,
* a set M of t further vertices with no arcs inside M,
* all arcs from A to M and all arcs from M to B,
* c pairwise disjoint arcs from B to A (the *back arcs*).

It has n = 2m + 2 + t vertices and minimum semi-degree exactly m: the vertices of M have in- and
outdegree m + 1, a vertex of A has outdegree at least m + t and indegree m or m + 1, and symmetrically
for B. Some vertex of A has indegree m because c ≤ m < |A|.

**Lemma.** On every cycle of G(m,c,t) the number of vertices of M equals the number of back arcs.

*Proof.* Let g = 0 on A and g = 1 on M ∪ B. The increment g(w) − g(u) of an arc uw is 1 for arcs from A to
M, −1 for back arcs, and 0 for all others. The increments around a cycle sum to 0, so the cycle has as many
arcs from A to M as back arcs. Every arc into M comes from A, so the first number is the number of vertices
of M on the cycle. ∎

**Theorem 2.** Let k ≥ 3, c ≥ 0 and m ≥ max(c, (c+3)/(k−2)). Then G(m,c,c+1) has minimum semi-degree
m ≥ n/k, it is strongly c-connected if c ≥ 1, and no family of edge-disjoint cycles, of any size, covers
its vertex set.

*Proof.* Here n = 2m + c + 3, so m ≥ n/k is equivalent to (k−2)m ≥ c + 3.

By the Lemma, edge-disjoint cycles together contain at most c vertices of M (each back arc is used at most
once), but |M| = c + 1.

For the connectivity, let c ≥ 1 and delete a set S of fewer than c vertices. As the back arcs are disjoint,
at least one of them, say ba, has both ends left. At least two vertices of M are left. The rest of A and the
rest of B are non-empty complete digraphs. Every remaining vertex of M has an arc from a and an arc to b.
So the remaining digraph has routes from A through M to B and from B through ba to A, and it is strongly
connected. ∎

Consequences:

* For every k ≥ 3 and every fixed c there are strongly c-connected counterexamples with n arbitrarily large.
* For k = 3, m = c + 3 is allowed, giving connectivity c = n/3 − 3 with minimum semi-degree n/3.
* For k ≥ 4, m = c is allowed once m ≥ 3/(k−3), so the connectivity can equal the minimum semi-degree,
  the largest value possible.
* The smallest strongly connected instance for k = 3 in this family has c = 1, m = 4, n = 12.

## 3. If one-vertex cycles were allowed

The paper's definition does not allow them in loopless digraphs. The conjecture would fail anyway. Take
G(m,c,c+k) with m ≥ max(c, (c+k+2)/(k−2)). Then n = 2m + 2 + c + k ≤ km. Cycles of length at least 2 that
are edge-disjoint cover at most c vertices of M, so at least k vertices of M need their own one-vertex cycle,
which is more than k − 1.

## 4. Verification

* `solution.lean` proves in Lean 4 with Mathlib the negation of the conjecture (`Swarm.solution`), its failure
  for every single k ≥ 3 (`Swarm.false_for_every_k`), and the strongly connected 12-vertex example
  (`Swarm.false_for_strongly_connected`). The checker accepted it as
  `own_arXiv_2309_11677_Conjecture_9_2_75b586c1`, with only the standard axioms. "Covered by k − 1 cycles" is read there as "at most k − 1", the
  weaker conclusion, so the disproof also covers the reading "exactly k − 1".
* `verify.py` builds G(m,c,c+1) for 3 ≤ k ≤ 8 and 0 ≤ c ≤ 3 and checks the minimum semi-degree and the exact
  vertex connectivity c. It also checks the Lemma on all cycles of four small instances.

Theorem 2 for general c and Section 3 are proved here on paper only.

## 5. What remains

The undirected theorem and the regular directed case (Theorem 1.3 of the paper, n large) are not affected.
It remains open here which natural extra condition gives a true statement for non-regular digraphs.
For instance, we do not know the least connectivity that suffices when k = 3.

**Prior art.** Web searches, searches of public trackers and of a local copy of recent arXiv papers, and GitHub
issue searches (some of which failed on rate limits) showed no earlier resolution. Zenodo, the Palomar registry
and Semantic Scholar could not be reached. We did not read the text of the journal version (Forum Math. Sigma 13, 2025)
or of the EUROCOMB'23 abstract, so a change of wording there is possible. Search extracts attribute the same conjecture to the abstract as
its Conjecture 1.7. The statement above is that of arXiv version 3.

## References

* A. Lo, V. Patel, M. A. Yıldız, arXiv:2309.11677v3; Forum of Mathematics, Sigma 13 (2025), DOI 10.1017/fms.2025.28.
* A. Ghouila-Houri's theorem on Hamilton cycles, reference [12] of the paper.
* H. Enomoto, A. Kaneko, Zs. Tuza, reference [8] of the paper (undirected conjecture); its resolution is
  reference [19] there. Both are cited through the paper.
