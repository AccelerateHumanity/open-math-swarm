# WOWII Conjecture 183: complete proof, checked in Lean

**Status.** Proved. The checker printed `PASS id=WrittenOnTheWallII_GraphConjecture183_5416d1a5`
(axioms: propext, Classical.choice, Quot.sound). File:
`lean/WrittenOnTheWallII_GraphConjecture183__GraphConjecture183_conjecture183/solution.lean`.

**Priority.** The Lean file of Formal Conjectures cites an earlier preprint by Barlas Ardıç,
doi:10.5281/zenodo.24696228, said to prove this conjecture. Zenodo is blocked on this machine, so the
preprint was not read and no comparison was made. Nothing here is claimed to be new. The argument below was
found without it.

## Statement
`WrittenOnTheWallII.GraphConjecture183.conjecture183`: for a connected graph G on a finite type with at least two
elements, `(graphSquare G).maxDegree + 2 * (graphSquare G).radius.toNat ≤ Ls G + b G`.
`Ls` is the largest number of leaves of a spanning tree, `b` the largest order of an induced bipartite subgraph,
`graphSquare` joins distinct vertices at distance at most 2. All quantities are finite here, so no junk value matters;
the formal statement is the intended one.

Notation: n = |V|. CDS = nonempty connected dominating set. N[X] = X and its neighbours.
A set is called bipartite if it induces a bipartite subgraph. If D is a CDS then Ls ≥ n − |D|: extend a spanning tree
of D by leaves.

## 1. Greedy lemma (`greedy`, `key`)
Let X be nonempty and connected, W ⊆ N[X] bipartite, |W| ≥ |X| + k, and suppose there is a vertex ρ₀ such that no
vertex outside N[X] is adjacent to a vertex of W other than ρ₀. **Then there are a CDS D and a bipartite set B with
|B| ≥ |D| + k**, so Ls + b ≥ n + k.

*Proof.* Keep a label l(z) for z ∉ N[X], constant along edges outside N[X], with l(z) = ρ whenever z ~ ρ ∈ W. At the start
l = ρ₀. If N[X] = V stop. Otherwise, if some t ∉ N[X] is adjacent to some y ∈ W, take these; if not, take any t ∉ N[X]
adjacent to a y ∈ N(X). In both cases y ∉ X. Replace X by X ∪ {y} and W by W ∪ {t}. In W the vertex t is adjacent to at
most l(t), so the new W is bipartite. New labels: in the first case t for every z with old label y, unchanged otherwise;
in the second case t for every z. This is consistent, because a vertex outside the new N[X] is not adjacent to y. ∎

With X = {x}, W = {x, y}, xy an edge: Ls + b ≥ n + 1 always.
Call G **tight** if |B| ≤ |D| + 1 for every CDS D and bipartite B. If G is not tight, Ls + b ≥ n + 2. For tight G the
lemma gives (`key`): if X is nonempty connected, W ⊆ N[X] bipartite and |W| ≥ |X| + 2, then **some z ∉ N[X] is adjacent
to a vertex of W** (even to one different from any prescribed ρ₀).

## 2. Tight graphs are claw-free (`claw`)
Suppose there is an induced claw. Among all pairs (X, R) with X nonempty connected, R ⊆ N(X) disjoint from X, |R| ≥ 3
and X ∪ R bipartite, take one with |X ∪ R| largest (the claw gives one). Two vertices ρ₁, ρ₂ of R have the same colour.
Apply `key` to X' = (X ∪ R) \ {ρ₁, ρ₂} and W = X ∪ R: some z ∉ N[X'] is adjacent to ρ₁ or ρ₂, and to nothing else in W.
So W ∪ {z} is bipartite. Moving the neighbour ρ of z from R to X and adding z to R gives a larger pair. Contradiction. ∎

## 3. Reduction
Let v have maximum degree Δ in G², F = {x : d(v,x) ≥ 3}, so Δ + 1 + |F| = n. Put R = rad(G²). Some w has
d_{G²}(v,w) ≥ R; let e = d(v,w). Then d_{G²}(v,w) ≤ ⌈e/2⌉, so 2R ≤ e + 1. A shortest path shows |F| ≥ e − 2.
If 2R ≤ |F| + 2, then Δ + 2R ≤ n + 1 ≤ Ls + b. Otherwise 2R = e + 1 = |F| + 3, e ≥ 3 is odd, F has exactly one vertex at
each distance 3, …, e, and Δ + 2R = n + 2. So it is enough to show that G is not tight. Suppose it is.

**e ≥ 5 (`leaf`).** Let y, q, p, w be the last four vertices of a shortest v–w path. The only neighbour of w is p. Apply
`key` to X = {q, p}, W = {y, q, p, w}, ρ₀ = y: some z ∉ N[X] is adjacent to q, p or w, which is impossible.

**e = 3.** Now w is the only vertex at distance ≥ 3 from v. This is the case the earlier note left open; sections 4 and 5
settle it.

## 4. A long odd hole through v and w (`pend`, `no_one`, `no_two`, `priv`, `exists_good`)
There is an induced path v, a, s, w. Let m ≥ 4 be the largest order of an induced path containing v and w, and P such
a path. Apply `key` to X = interior of P, W = P: some z outside N[X] is adjacent to an end of P; by maximality to both.
So P ∪ {z} is an induced cycle of length m + 1.

If m + 1 is odd, take C = P ∪ {z}. If m + 1 is even, call the cycle H. For every edge xy of H, `key` with X = H \ {x, y},
W = H gives z ∉ N[X] adjacent to x or y. It is adjacent to both: if, say, y is not a neighbour, H minus a neighbour of x
that is not v or w, plus z, is an induced path of order m + 1. (Not both neighbours of x are in {v, w}, as d(v,w) = 3.)
Let c₁ = v and c₂, c₃ be the next vertices of H; c₂ ∉ {v, w}. Take t₁ for c₁c₂ and t₂ for c₂c₃. If t₁ ≁ t₂, then
H − c₂ + t₁ + t₂ is an induced path of order m + 2 through v, w, a contradiction. So t₁ ~ t₂, and this set is an induced
cycle C of odd length m + 2.

In both cases C is an induced odd cycle through v and w with length ℓ > m. As d(v,w) = 3, ℓ ≥ 6, hence ℓ ≥ 7.
Since no induced path of order ℓ contains v and w:

> (E) no z ∉ C has exactly two neighbours on C that are consecutive

(remove from C one of these two that is not v or w; they are not both in {v, w}).

## 5. Contradiction from C (`step1`, `step2`, `chord`, `no_good`)
Write C = x₀, …, x_{ℓ−1}, indices mod ℓ, starting at any vertex and in any direction. For 4 ≤ j ≤ ℓ − 2 let F(j) say: some
u ∉ C has N_C(u) = {x₁, x₂, x_j, x_{j+1}}.

**Step 1.** If F(j) holds for some j, some t ∉ C has N_C(t) = {x₀, x₁, x₂, x₃}.
*Proof.* X = {u, x₄, …, x_{ℓ−1}} is connected with ℓ − 3 vertices; W = C \ {x₀} ⊆ N[X] is a path with ℓ − 1. By `key` some
z ∉ N[X] is adjacent to W. Then N_C(z) ⊆ {x₀, x₁, x₂, x₃} and z ≁ u. Claws at x₁ {x₀, u, z}, x₂ {x₃, u, z},
x₀ {x₁, x_{ℓ−1}, z}, x₃ {x₂, x₄, z} show z ~ x₀ ⇔ z ~ x₁ and z ~ x₂ ⇔ z ~ x₃. One pair alone contradicts (E). ∎

**Step 2.** If such a t exists, F(k) holds for every k with 4 ≤ k ≤ ℓ − 2.
*Proof.* X = {t} ∪ C \ {x₁, x₂, x_k, x_{k+1}} is connected (t ~ x₀, x₃) with ℓ − 3 vertices; W = C \ {x₁} ⊆ N[X] has ℓ − 1.
Some z ∉ N[X] is adjacent to W, N_C(z) ⊆ {x₁, x₂, x_k, x_{k+1}}, and claws at these four vertices give z ~ x₁ ⇔ z ~ x₂ and
z ~ x_k ⇔ z ~ x_{k+1}. By (E), z is adjacent to all four. ∎

**Conclusion.** Let x₁ = v, w = x_b. Since d(v,w) = 3, 4 ≤ b ≤ ℓ − 2. As ℓ ≥ 7 there is j₀ ∈ {4, 5}, j₀ ≠ b. The vertex x_{j₀} is
not w and not adjacent to v, so v and x_{j₀} have a common neighbour u, and u ∉ C. The claw at v {x₀, x₂, u} gives u ~ x₀ or
u ~ x₂; by reflection assume u ~ x₂ (then only 4 ≤ j₀ ≤ ℓ − 2 is known). The claw at x_{j₀} gives u ~ x_{j₀−1} or x_{j₀+1}. So
u ~ x₁, x₂, x_j, x_{j+1} with 3 ≤ j ≤ ℓ − 2, and j = 3 only if j₀ = 4. Three pairwise non-adjacent neighbours would form a claw at u,
so u has no other neighbour on C.

* j ≥ 4: F(j) holds, so by Steps 1 and 2 F(b) holds, and its vertex is adjacent to x₁ = v and x_b = w. Contradiction to d(v,w) = 3.
* j = 3: then b ≥ 5 and N_C(u) = {x₁, x₂, x₃, x₄}. Step 2, with indices shifted by one, gives y with N_C(y) = {x₂, x₃, x_b, x_{b+1}}.
  Steps 1 and 2, now with the pair x_b, x_{b+1} in the role of x₁, x₂, give a vertex with neighbours x_b, x_{b+1}, x₁, x₂.
  It is adjacent to v and w. Contradiction. ∎

## Lean
The section names above give the matching lemmas. Holes are periodic functions ℤ → V. The lemma `Ls_ge` (a CDS gives a spanning
tree with many leaves) and the definition `Cn` of connectedness are taken from this project's accepted file for Conjecture 177.
No `sorry`, no added axioms.

## Checks of the earlier note
Its reduction to radius 3 with a unique far vertex is consistent with section 3 (it is reproved here by a shorter route). Its
gap (section 4 there) is closed by sections 4 and 5. Computation (`scratch/solve/gc183/tight.c`): among all connected graphs
with 3 ≤ n ≤ 9 the bound |D| ≤ |B| − 1 always holds, and no tight graph has a vertex of eccentricity 3 with exactly one vertex
at distance 3. This agrees with the theorem.

## Remaining uncertainty and sources not opened
None about the formal statement beyond trust in Lean, Mathlib and the checker. Not opened: the Ardıç preprint (Zenodo), the WOWII
register, the Palomar registry. GitHub searches were stopped by a rate limit. Web searches returned no other resolution.
