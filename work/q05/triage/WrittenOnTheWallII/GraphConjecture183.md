# WOWII Conjecture 183: reduction to one configuration of radius 3 (partial)

**Status.** Partial. This is NOT a complete proof. An unrefereed preprint (B. Ardıç, doi:10.5281/zenodo.24696228,
cited in the Lean file) is said to prove the whole conjecture; Zenodo is blocked on this machine, so it was not
opened, and nothing below was compared with it. No novelty is claimed. In particular Lemma 1 without a root is
credited, in an earlier agent's notes, to DeLaViña and Waller; that paper was not opened either.

## Formal statement
`WrittenOnTheWallII.GraphConjecture183.conjecture183`: for a connected graph G on a finite nontrivial vertex type,
`((graphSquare G).maxDegree : ℝ) + 2 * (graphSquare G).radius.toNat ≤ Ls G + b G`.
Here `graphSquare` joins distinct vertices at distance ≤ 2, `b` is the largest order of an induced bipartite subgraph,
and `Ls` the largest number of leaves (degree-1 vertices) of a spanning tree. G is finite and connected, so no junk
value occurs. The formal statement agrees with the informal one.

Notation: n = |V|, r = rad G, b = b(G), γ = least size of a connected dominating set (CDS).
For n ≥ 3, Ls = n − γ. (Non-leaves of a spanning tree form a CDS; conversely extend a spanning tree of a CDS by leaves.)
For n = 2 the claim reads 1 + 2 ≤ 2 + 2. From now on n ≥ 3.

## 1. Rooted lemma
**Lemma 1.** H connected with at least two vertices, x a vertex. Some CDS D of H contains x and has |D| ≤ b(H) − 1.

*Proof.* Induction on |H|. If x dominates H take D = {x}; b(H) ≥ 2. Otherwise look at the components of H − N[x].
Pick y₁ ∈ N(x) attached to some component, let U₁ be the union of all components attached to y₁; pick y₂ ∈ N(x)
attached to a component outside U₁, let U₂ be the union of the remaining components attached to y₂; and so on until
all are used, giving y₁,…,y_k. Each H_j = G[U_j ∪ {y_j}] is connected, smaller than H (it omits x), and has ≥ 2
vertices. Take D_j ∋ y_j for H_j by induction and a maximum bipartite set B_j of H_j.
D = {x} ∪ ⋃D_j is a CDS containing x, of size ≤ 1 + Σ(b(H_j) − 1).
B = {x} ∪ B₁ ∪ ⋃_{j≥2}(B_j \ {y_j}): different U_j are not joined, y₁ is not attached to U_j for j ≥ 2, and x has at
most the neighbour y₁ in B. So B is bipartite and |B| ≥ 1 + b(H₁) + Σ_{j≥2}(b(H_j) − 1) ≥ |D| + 1. ∎

Hence γ ≤ b − 1, i.e. Ls + b ≥ n + 1. Call G *tight* if γ = b − 1.

## 2. Everything except r = 3 with a unique far vertex
rad(G²) = ⌈r/2⌉. If r ≤ 2, the right side is at most n − 1 + 2 = n + 1. If r ≥ 3, every vertex has vertices at each
distance 3,…,r, so Δ(G²) ≤ n + 1 − r. For r even the right side is ≤ n + 1. For r odd it is ≤ n + 1 unless
Δ(G²) = n + 1 − r exactly, when it is n + 2. So only this case is left:

> r ≥ 3 odd, and some v has exactly one vertex x_i at distance i for each 3 ≤ i ≤ r, and none further.

**r ≥ 5.** The only neighbours of x_i (4 ≤ i ≤ r) are x_{i−1} and x_{i+1} (if i < r). Let H = G − {x₄,…,x_r}; it is connected.
Lemma 1 at x₃ gives D_H ∋ x₃ with |D_H| ≤ b(H) − 1. D_H ∪ {x₄,…,x_{r−1}} is a CDS of size ≤ b(H) − 1 + r − 4.
A bipartite set of H plus the pendant path x₄…x_r is bipartite, so b ≥ b(H) + r − 3. Thus γ ≤ b − 2 and
Ls + b ≥ n + 2. ∎

**What remains (r = 3).** rad G = 3 and v has exactly one vertex w at distance 3 (and none further): show G is not tight.

## 3. The remaining case
N₁, N₂ are the vertices at distance 1, 2 from v; S = N(w) ⊆ N₂; V = {v} ∪ N₁ ∪ N₂ ∪ {w}. Every eccentricity is ≥ 3.

**Lemma 2 (roots).** G connected, X a nonempty connected set, R ⊆ N(X), G[X ∪ R] bipartite, and no component of
G − N[X] is attached to two vertices of R. Then b − γ ≥ |R|.
*Proof.* For ρ ∈ R let U_ρ be the union of components attached to ρ; group the other components with
y₁, y₂,… ∈ N(X) as in Lemma 1. Let H_ρ = G[U_ρ ∪ {ρ}], H_j as before, B_ρ, B_j maximum bipartite sets, and D_ρ ∋ ρ,
D_j ∋ y_j from Lemma 1 (D_ρ = ∅ if U_ρ = ∅, and then b(H_ρ) = 1). D = X ∪ ⋃D_ρ ∪ ⋃D_j is a CDS of size
≤ |X| + Σ(b(H_ρ) − 1) + Σ(b(H_j) − 1). B = X ∪ ⋃B_ρ ∪ ⋃(B_j \ {y_j}) has size ≥ |X| + Σb(H_ρ) + Σ(b(H_j) − 1).
It is bipartite: X is not adjacent to any component; different groups are not joined; ρ is attached only to U_ρ; so
G[B] is a subgraph of G[X ∪ R] with bipartite graphs glued on at single vertices ρ (or disjoint from it). ∎

**Fact A.** In the remaining case b ≥ 6; so if G is tight then γ ≥ 5.
*Proof.* Take s ∈ S and a ∈ N₁ ∩ N(s). Some t has d(a,t) ≥ 3. As v, N₁ and w are within 2 of a, t ∈ N₂.
Take a' ∈ N₁ ∩ N(t). Then a' ≁ a, t ≁ a, t ≁ s. The edges among v, a, a', s, t, w are va, va', as, sw, a't and
possibly sa', wt. All of them join {v,s,t} to {a,a',w}. ∎

**Fact B.** Suppose G is tight, a ∈ N₁, s ∈ S, a ~ s. Then N₁ ⊄ N[a] and S ⊄ N[s]; and for ALL c ∈ N₁ \ N[a] and
s' ∈ S \ N[s] some component of G[N₂ \ (S ∪ N(a) ∪ N(s))] is attached to both c and s'. The same holds for two
non-adjacent c, c' ∈ N₁ \ N[a], and for two non-adjacent s', s'' ∈ S \ N[s].
*Proof.* N₁ ⊄ N[a] was shown in Fact A (a'). Let X = {v,a,s,w}, an induced path. N[X] ⊇ N₁ ∪ S, and G − N[X] is the graph
in the statement. Colour v, s with 0 and a, w with 1. Vertices of N₁ \ N[a] can only see v, s in X and get colour 1;
vertices of S \ N[s] can only see a, w and get colour 0. So {c,s'} is always an admissible R (whether or not c ~ s'),
and so are the non-adjacent pairs. If no component were attached to both, Lemma 2 would give b − γ ≥ 2.
Finally suppose S ⊆ N[s] and let c ∈ N₁ \ N[a]. Use X₀ = {v,a,s}, which dominates N₁, S and w. The components of G − N[X₀]
lie in N₂ \ S, so w is not attached to them. Group those attached to c at c and the rest as in Lemma 1. The CDS has size
≤ 3 + (b(H_c) − 1) + Σ(b(H_j) − 1), and {v,a,s,w} ∪ B_c ∪ ⋃(B_j \ {y_j}) is bipartite of size
≥ 4 + b(H_c) + Σ(b(H_j) − 1): difference 2, contradiction. ∎

**Fact C (odd holes; any tight graph that is not complete).** There are X, ρ₁, ρ₂ as in Lemma 2 (R = {ρ₁,ρ₂}), and a
component K of G − N[X], with N_K(ρ₁) = N_K(ρ₂) ≠ ∅ and ρ₁, ρ₂ of opposite colours in G[X ∪ R]. A shortest ρ₁–ρ₂ path
in G[X ∪ R] closed up by any t ∈ N_K(ρ₁) is an induced odd cycle (possibly a triangle).
*Proof.* Admissible (X,R) with |R| = 2 exist: a vertex with two non-adjacent neighbours. Choose one with |G − N[X]| least.
By Lemma 2 some component K is attached to both roots. Let t ∈ K ∩ N(ρ₁). If t ≁ ρ₂, or if ρ₁, ρ₂ have the same colour, then
(X ∪ {ρ₁}, {ρ₂,t}) is admissible (t has no neighbour in X) and leaves fewer vertices, a contradiction. So t ~ ρ₂ and the
colours differ. Exchange the roles of ρ₁ and ρ₂. The shortest path has odd length and t sees only its ends. ∎

## 4. The gap
To finish one must contradict Fact B (used for every edge a–s between N₁ and S) from rad G = 3. The pattern still to be
excluded is an odd hole v,c,k₁,…,k_l,s',w,s,a with k_i ∈ N₂ \ S (C₇ when l = 1), together with the N₁-neighbours
of s' and of the k_i, which exist because d(v,·) = 2. I did not manage this in general.

## 5. Checks
`scratch/WrittenOnTheWallII_GraphConjecture183/check.py` computes b, γ and the rooted γ exactly. It covered all 995 connected
graphs with 2 ≤ n ≤ 7 and 223,596 random graphs of radius 3 with 8 ≤ n ≤ 11, built so that some vertex has
exactly one vertex at distance 3 (repeats not removed). Lemma 1, the conjecture, b ≥ 6 and γ ≤ b − 2 in the remaining case held
every time. None of the random graphs was tight, so this is only weak evidence for the hard case.
Lemma 2 and Facts B and C were checked by hand only. Nothing is formalized in Lean.

## Sources not opened
The preprint and its Lean companion (Zenodo), the WOWII register, the Palomar registry, the DeLaViña–Waller paper.
GitHub searches were partly cut off by a rate limit.
