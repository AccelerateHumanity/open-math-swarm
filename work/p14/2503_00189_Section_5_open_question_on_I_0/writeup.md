# Avoiding I_0 guarantees proper 3-colourability

**Source.** B. I. Szabó, *Coloring one-headed directed hypergraphs*, arXiv:2503.00189v1, Section 5:
"It is open whether avoiding the hypergraph I_0 guarantees proper 3-colorability."

**Verdict.** Yes. Complete proof below, formalized in Lean 4 (`solution.lean`, accepted by our checker,
id `own_arXiv_2503_00189_Section_5_open_questi_a802b844`; axioms propext, Classical.choice, Quot.sound).

**Theorem.** Let H be a finite 3-uniform hypergraph in which every hyperedge has two tail-vertices and
one head-vertex. If H has no two hyperedges ab -> e, cd -> e with a, b, c, d, e distinct, then H has a
proper 3-colouring. (By the example in the source, 3 cannot be replaced by 2.)

**Credit.** The answer already follows from Step 1 below together with a published theorem: Anastos,
Lamaison, Steiner, Szabó, *Majority colorings of sparse digraphs*, arXiv:1911.01954, Theorem 3 (digraphs
of maximum out-degree at most 4 are majority 3-choosable). What appears to be new is the reduction in
Step 1. Steps 2-4 give a self-contained proof of the case needed. Step 4 is their Theorem 11/12 in
simplified form; Step 3 replaces their use of Brooks' theorem and the separate case K_7.

## Proof

**Step 1, reduction.** Fix a vertex e. The tails of the hyperedges with head e are 2-sets that do not
contain e and pairwise intersect. So there are none, or all contain a common vertex a, or they all lie in
a triple {a,b,c} with each of a,b,c in some tail. Put N(e) = {}, {a}, {a,b,c} respectively. Then e is not
in N(e), |N(e)| <= 3, and every tail t with head e has 2|N(e) ∩ t| > |N(e)|. Let D be the digraph with
out-neighbourhoods N(e). Suppose F is a 3-colouring in which every e shares its colour with at most half
of N(e). If a hyperedge t -> e were monochromatic, all of N(e) ∩ t, more than half of N(e), would have the
colour of e, a contradiction. So F is proper for H.

**Step 2, good sets.** Call X ⊆ V *good* if every nonempty U ⊆ X has a nonempty U0 ⊆ U such that no arc
goes from U0 to U \ U0 and D[U0] is bipartite.
(a) If D[X] is bipartite, X is good (U0 = U).
(b) If X is good, v ∉ X, and no arc goes from X to v, then X ∪ {v} is good: if U ≠ {v}, use U0 of U \ {v};
if U = {v}, use U itself (there are no loops).

**Step 3, claim.** If all out-degrees are at most 3, every A ⊆ V is a union of three disjoint good sets.
Induction on |A|; degrees are taken in D[A].

* Some v in A has in-degree at most 2. Split A \ {v}, and add v to a part containing no in-neighbour of v;
  this part stays good by (b).
* Otherwise all in-degrees are at least 3. As their sum is the sum of the out-degrees, at most 3|A|, all
  in-degrees are exactly 3, and every vertex has at most 6 neighbours in A. Fix v in A. Starting with
  A \ {v}, repeatedly delete a vertex with a neighbour (in A) outside the current set.
  - If this stops at a nonempty K, then no arc joins K and A \ K, and both are smaller than A. Split both by
    induction and unite the parts in pairs. Unions are good: if U meets K, use the U0 of U ∩ K, otherwise U
    lies in A \ K.
  - If it deletes everything, colour the vertices in the reverse order. Each vertex has at most 5
    neighbours among those coloured before it, so 6 colours suffice for a proper colouring of A \ {v}. The
    in-neighbours of v use at most 3 colours; let i, j be two others. Pair the six colours as {i,j} and two
    more pairs. The three unions of two colour classes are bipartite, hence good, and v can be added to the
    part of {i,j} by (b).

**Step 4, from three good sets to a majority 3-colouring.**

*Lemma.* If U is good and p is a 2-colouring of V \ U, then p extends to V so that every x in U shares its
colour with at most half of N(x). Induction on |U|. If some x in U has a colour b on at least half of N(x)
inside V \ U, give x the other colour and apply induction to U \ {x}; whatever follows, x differs from at
least half of N(x). Otherwise, for every x in U and each colour, fewer than half of N(x) lies in V \ U with
that colour. Take U0 from goodness, colour it by its bipartition, and apply induction to U \ U0. For x in U0
the out-neighbours lie in U0, with the other colour, or in V \ U; so fewer than half share the colour of x.
(Subsets of good sets are good.)

Let V = X_0 ∪ X_1 ∪ X_2 with good parts (Step 3), indices mod 3. Vertices of X_i will use the two colours other
than i. For each i apply the Lemma to X_i with colours i+1, i+2, where every vertex outside X_i is precoloured:
X_{i+1} by i+2 and X_{i+2} by i+1. Let F on X_i be the colouring obtained for i. Let x ∈ X_i, y ∈ N(x),
F(y) = F(x). If y ∈ X_i, the i-th colouring agrees at x and y. If y ∈ X_{i+1}, then F(y) ≠ i+1 and
F(y) = F(x) ≠ i, so F(y) = i+2, the precolour of y; likewise for X_{i+2}. So all out-neighbours sharing the
colour of x under F do so in the i-th colouring, and they are at most half of N(x). With Step 1 this
proves the theorem. ∎

## Checks

* Lean: the statement quantifies over all finite types V and all finite sets of hyperedges (tail, head) with
  |tail| = 2 and head not in tail. The same triple with different heads is allowed.
* `check.py` tests random maximal I_0-free hypergraphs with 5 to 12 vertices by SAT; output in `check.out`.
  No counterexample to 3-colourability.

## Prior art and what remains uncertain

Web searches and our trackers show no earlier answer. The repository 1337isnot1337/solved-conjectures has a
counterexample to Conjecture 1.3 of the source (several heads); it does not concern this question. GitHub issue
search was rate-limited on most queries, and Zenodo, the Palomar registry and Semantic Scholar could not be
opened, so an earlier observation of the same reduction cannot be excluded.

## References

1. B. I. Szabó, Coloring one-headed directed hypergraphs, arXiv:2503.00189.
2. M. Anastos, A. Lamaison, R. Steiner, T. Szabó, Majority colorings of sparse digraphs, arXiv:1911.01954.
3. B. Keszegh, Coloring directed hypergraphs, Discrete Math. 346 (9), 2023, arXiv:2205.11271 (cited, not read).
