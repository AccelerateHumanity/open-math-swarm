# Conjecture 54 of "Global coalitions in graphs" (arXiv:2509.15386v4)

**Verdict: already solved; the mathematics is not new here.** A complete prose proof is public in issue
[the-omega-institute/trureturing#45332](https://github.com/the-omega-institute/trureturing/issues/45332)
(opened 2026-12-18 by GitHub user ElonSG, last updated 2026-12-20 when read on 2026-12-25). It credits the
star-cover upper bound to GPT Pro, says a separate Codex session checked it, and lists Lean verification as pending.
We read that proof in full and found it correct. The proof below uses the same idea (a spanning star forest).
It was obtained before we read the text of the issue, but later than its publication, so we claim no priority.

**What this folder adds:** a Lean 4 / Mathlib proof of the full statement, both bounds (`solution.lean`), accepted by our
checker as `own_arXiv_2509_15386_Conjecture_54_1b6ef82d` with axioms `propext`, `Classical.choice`, `Quot.sound` only.
We found no earlier formal proof, within the search limits listed below.

## Statement

A set S is a *global dominating set* of G if it dominates both G and its complement. Two disjoint sets form a *global
coalition* if neither is a global dominating set but their union is. A *gc-partition* is a partition of V(G) in which no
class is a global dominating set and every class forms a global coalition with another class. GC(G) is the maximum number
of classes. For G = K_{n_1,...,n_m}, n_1 >= ... >= n_m >= 1, m >= 2:

    GC(G) = max { F(t) : 1 <= t <= m, t <= n_m },   F(t) = t + sum_{i<=t} (n_i - t + 1) = (2-t)t + sum_{i<=t} n_i.

The paper proves ">=" (Proposition 6) and equality for m = 2 (Observation 5) and m = 3 (Theorem 7).

## Proof

**Transversals.** S is globally dominating iff it meets every part. The complement of G is a disjoint union of cliques on
the parts, so dominating it means meeting every part. Such an S also dominates G, because m >= 2.

**Upper bound.** Join two classes of a gc-partition when they form a global coalition. This graph has no isolated vertex, so
it has a spanning star forest in which every star has a leaf (take a spanning subgraph without isolated vertices that has
fewest edges). Let H_1,...,H_t be the centres. H_i is not a transversal; choose a part j_i that it misses. Then:

1. A centre and one of its leaves together meet every part, so every star contains a vertex of every part. Stars are
   disjoint, hence t <= n_m.
2. Every leaf of star i meets part j_i.

Let J = {j_1,...,j_t} and q = |J|, so 1 <= q <= min(t,m). For j in J let s_j be the number of stars with j_i = j and l_j the
number of their leaves. Part j contains a vertex from each of these leaves and one from each of the other t - s_j stars, all
distinct, so l_j + t - s_j <= n_j. Summing over J, the number of classes is

    t + sum_J l_j <= 2t + sum_J (n_j - t) = (2-q)t + sum_J n_j <= (2-q)t + sum_{i<=q} n_i.

* q >= 2: since t >= q, this is at most (2-q)q + sum_{i<=q} n_i = F(q), and q is admissible (q <= m, q <= t <= n_m).
* q = 1, t = 1: the bound is n_1 + 1 = F(1).
* q = 1, t >= 2: the bound is n_1 + t <= n_1 + n_m <= n_1 + n_2 = F(2), and 2 is admissible (2 <= m, 2 <= t <= n_m).

**Lower bound (Proposition 6).** Number parts and vertices from 0 and let t be admissible. A vertex (i,a) with i < t and
(a = i or a >= t) is a class by itself. Any other (i,a) goes to H_a if a < t and to H_0 if a >= t. H_k misses part k and
meets every other part, so H_k and any singleton in part k are partners; (k,k) is such a singleton. A singleton is not a
transversal since m >= 2. There are t + sum_{i<t} (n_i - t + 1) classes. QED

## Checks

* `solution.lean`: the full statement for all m and all part sizes.
* `check.py`: exact integer programming over the traces of classes on the parts. It agrees with the formula in 294 cases:
  m = 2, 3 with n_i <= 7, m = 4 with n_i <= 6, m = 5 with n_i <= 4.

## Limits of the prior-art search

Zenodo, the Palomar registry and Semantic Scholar were not reachable, and some GitHub searches were refused by the rate limit.
On the default branch of trureturing (2026-12-25) the only file on global coalitions concerns Problem 58, a different question.
We did not examine that repository's other branches beyond their names.

## References

* M. Anholcer, N. Besharati, D. A. Mojdeh, M. R. Samadzadeh, Global coalitions in graphs, arXiv:2509.15386v4 (Definitions 1-2,
  Proposition 6, Theorem 7, Conjecture 54).
* the-omega-institute/trureturing, issue #45332 (the earlier proof).
