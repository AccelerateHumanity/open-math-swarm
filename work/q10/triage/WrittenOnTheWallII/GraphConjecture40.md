# WOWII Conjecture 40: a link with the double Hall / Λ-deficiency conjectures

Status: partial result. The conjecture is NOT settled here. The argument has not been reviewed by anyone else and is not in Lean.

## Formal statement

`WrittenOnTheWallII.GraphConjecture40.conjecture40`: for a finite connected graph G with more than one vertex,
`⌈(p(G) + b(G) + 1)/2⌉ ≤ f(G)`, where p = `pathCoverNumber` (least number of disjoint paths, one-vertex paths allowed,
covering V), b = largest induced bipartite subgraph, f = `largestInducedForestSize`. The definitions have no junk-value
problem for finite nonempty graphs. As f is an integer, the statement is 2f ≥ p + b + 1.

## Notation

G is a connected bipartite graph on n ≥ 2 vertices with sides A, B, |A| = a, |B| = b, so b(G) = n = a + b. Put τ = n - f.
Let ℓ = n - p be the largest number of edges of a linear forest (disjoint union of paths) in G. The conjecture for G reads
ℓ ≥ 2τ + 1 (this deficiency form is in Ozols's note).
For S ⊆ A let Λ(S) be the set of vertices of B with at least two neighbours in S, def(S) = |S| - |Λ(S)|, and
k = max def(S) over S ⊆ A. Then k ≥ 1 (take |S| = 1).

Lavrov-Vandenbussche conjecture (LV), arXiv:2310.05248, Conjecture 1: at most k disjoint paths cover A.
Salia's conjecture: if |A| ≥ 2 and |Λ(S)| ≥ |S| whenever |S| ≥ 2 ("double Hall property"), some cycle covers A.

## Results

**Lemma 1.** f ≥ b + k. If some S with def(S) = k has Λ(S) ≠ ∅, then f ≥ b + k + 1.
Proof. Let def(S) = k. In G[S ∪ (B \ Λ(S))] every vertex of B has at most one neighbour in S, so it is a disjoint union
of stars and isolated vertices, a forest with |S| + b - |Λ(S)| = b + k vertices. If y ∈ Λ(S), add y: its neighbours in S
are centres of different components, so the graph stays a forest. ∎

**Theorem 2.** Suppose at most k disjoint paths of G cover A. Then ℓ ≥ 2τ, that is 2f ≥ p + b(G).
Moreover ℓ ≥ 2τ + 1, the full conjecture for G, if in addition one of the following holds:
(a) n + p is odd; (b) some S with def(S) = k has Λ(S) ≠ ∅; (c) fewer than k paths suffice to cover A;
(d) some system of k disjoint paths covering A, all with both ends in A, has an end adjacent to a vertex of B off the paths.
Proof. Delete the end vertices in B from the paths. We get j ≤ k disjoint paths covering A with both ends in A
(possibly single vertices). A path with r vertices in A has 2(r-1) edges, so together they have 2(a - j) edges, and
ℓ ≥ 2(a - k) ≥ 2(a + b - f) = 2τ by Lemma 1. In (b) Lemma 1 gives ℓ ≥ 2τ + 2, in (c) j ≤ k - 1 gives 2τ + 2, and in (d) one
edge can be added. In (a), 2f ≥ p + n with p + n odd forces 2f ≥ p + n + 1. ∎

**Addendum to Theorem 2, condition (e).** Suppose some y ∈ B has a neighbour in every S with def(S) = k, and LV holds for the graph G'
obtained by adding to A a vertex x0 adjacent only to y. Then ℓ ≥ 2τ + 1.
Proof. By (b) we may assume Λ(S) = ∅ whenever def(S) = k. For such S the vertex y has exactly one neighbour in S, so
def'(S ∪ {x0}) = k + 1 - 1 = k. If def(S) ≤ k - 1, then def'(S ∪ {x0}) ≤ k. So the maximum deficiency of G' is at most k, and at
most k disjoint paths with ends in A ∪ {x0} cover A ∪ {x0}; they have at least 2(a + 1 - k) edges. Deleting x0, of degree 1 in G',
leaves at least 2(a - k) + 1 ≥ 2τ + 1 edges. (Case (b) uses LV for G, so assume LV for G as well.) ∎
So for a side with at most 6 vertices, condition (e) gives the full conjecture. It can fail: take two copies of the bipartite graph with
A-side {1,2,3} and two B-vertices adjacent to each pair, joined by an edge; no y meets all optimal S there (this graph is not a
counterexample to the conjecture).

**Proposition 3 (k = 1).** If k = 1, a ≥ 2, and Salia's conjecture holds for (A, B), then ℓ ≥ 2τ + 1.
Proof. If some S with |S| ≥ 2 has def(S) = 1, then Λ(S) ≠ ∅, and f ≥ b + 2 by Lemma 1. Then τ ≤ a - 2.
Add to B one new vertex z adjacent to all of A. The new graph has the double Hall property, so it has a cycle through A.
If the cycle uses z, delete z: a path covering A with 2a - 2 ≥ 2τ + 2 edges. If not, delete an edge: 2a - 1 edges. Otherwise
def(S) ≤ 0 for all |S| ≥ 2, G itself has the double Hall property, and a cycle through A minus one edge
has 2a - 1 = 2(a + b - (b + 1)) + 1 ≥ 2τ + 1 edges. ∎

**Theorem 4 (unconditional, using published theorems).** Let G be a connected bipartite graph with n ≥ 2 such that
(i) one of its sides has at most 7 vertices (the other side may be arbitrarily large), or (ii) its maximum degree is at most 3.
Then 2f ≥ p + b(G). So Conjecture 40 holds for G if n + p is odd, and in general the bound is missed by at most 1.
In case (i) the full conjecture holds when k = 1 for that side.
Proof. (ii) is Theorem 5 of arXiv:2310.05248 (LV for maximum degree 3) with Theorem 2.
(i) Let A be the side with a ≤ 7. If a = 1, G is a star: f = n, ℓ ≥ 1 = 2τ + 1. If a ≥ 2, add k vertices to B, each adjacent to all
of A. For |S| ≥ 2 the new |Λ(S)| is |Λ(S)| + k ≥ |S|, so the new graph has the double Hall property. For 3 ≤ a ≤ 7 it has a cycle
through A by Theorem 1.5 of arXiv:2502.10903 (stated there for the weaker "snp" property; the authors note that the double
Hall property implies it); for a = 2 two common neighbours give a 4-cycle. If the cycle uses t ≥ 1 new vertices, deleting them leaves
t ≤ k paths covering A; if it uses none, delete an edge. So at most k paths cover A, and Theorem 2 applies. For k = 1 use
Proposition 3, whose proof needs cycles only for the same side A. ∎

**Corollary 5.** LV implies 2f ≥ p + b(G) for every connected bipartite graph; Salia's conjecture implies LV (Lavrov and
Vandenbussche) and also the full Conjecture 40 for bipartite graphs with k = 1 on one side. Equivalently, a bipartite graph with
2f < p + b(G) would disprove LV and Salia's conjecture.

## What remains open

- The last unit when k ≥ 2, n + p is even, every optimal S has Λ(S) = ∅, and f = b + k.
- LV and Salia's conjecture themselves, hence bipartite graphs outside Theorem 4 and the known cases.
- Non-bipartite graphs: nothing is proved here. The step from bipartite to general graphs is a separate open problem
  (Ozols proves, conditionally on the bipartite case, only ℓ + 2o ≥ 2τ + 1, o = n - b(G), instead of ℓ + o ≥ 2τ + 1).

## Prior art and sources

- C. Ozols, github.com/cozuya/wowii-conjecture-40 (read: README, ATTACK.md, parts of paper/paper.tex). All connected graphs with at most 11
  vertices are reported verified there. The note cites Lavrov-Vandenbussche as the nearest related work, with an identity
  between two deficiencies, and calls a direct transfer of their machinery obstructed. In the parts read, the implication above is not stated.
- arXiv:2310.05248, arXiv:2502.10903: text read in part (statements, and some proofs); their theorems are used, not rechecked.
- Not opened: GitHub issue 4702, the Zenodo record, the Palomar entry, and the candidate proof by L. Rutz (4 December 2026) mentioned
  in an earlier note. Web searches gave no proof of the conjecture. No claim of novelty is made.

## Check by computer

Script: scratch/WrittenOnTheWallII_GraphConjecture40/check.py, run with arguments `1 600`. It computes f, ℓ and k exactly for 600 random connected
bipartite graphs with 2 ≤ a ≤ 5, 1 ≤ b ≤ 7 and asserts Lemma 1, ℓ ≥ 2(a - k), ℓ ≥ 2a - 1 when k = 1 and Λ(S) = ∅ for all optimal S,
and ℓ ≥ 2τ + 1. No assertion failed. (An earlier run stopped on an assertion that was wrong as written: it demanded
ℓ ≥ 2(a - k) + 1 for k = 1 without the condition on Λ(S), which the text above never claims.) This is a sanity check on tiny
graphs, inside the range n ≤ 11 already reported verified by Ozols except for a few with n = 12; it is not evidence for the open part.
