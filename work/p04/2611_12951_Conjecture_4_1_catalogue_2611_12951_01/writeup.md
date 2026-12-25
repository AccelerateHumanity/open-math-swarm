# Average eccentricity of Eulerian digraphs: proof of Conjecture 4.1 of arXiv:2611.12951

**Source.** F. J. Osaye, *On the average eccentricity of Eulerian and bipartite Eulerian digraphs*, arXiv:2611.12951v1, Conjecture 4.1.

**Statement.** Digraphs are finite, without loops or multiple arcs (opposite arcs allowed). D is Eulerian if it is strong and deg^+(v) = deg^-(v) for all v. There is an absolute constant c such that every Eulerian digraph D of order n and minimum degree δ satisfies avec(D) ≤ 3n/(δ+2) + c.

**Verdict.** True; the proof below gives c = 1000 (no attempt to optimise). It is formalized in `solution.lean` and was accepted by the project's Lean checker (id `own_arXiv_2611_12951_Conjecture_4_1_5b5248e9`; axioms: propext, Classical.choice, Quot.sound). With the paper's examples avec = 3n/(δ+2) − 2 (δ ≥ 2) the bound is sharp up to the additive constant.

The bipartite Conjecture 5.1 of the same paper is **not** treated here.

## Proof

Write N = δ+1, k = diam(D), d(v,y) = k, and D₀ = k(N+1) − 3n. "Adjacent" means joined by an arc in at least one direction. A *clique* is a set with all arcs in both directions between distinct members. Constants below are those of the Lean file.

**Small δ.** If δ ≤ 1 then ecc(w) ≤ n−1 < 3n/(δ+2) (n = 1 included). Let δ ≥ 2, so N ≥ 3.

### 1. Layers inside a region
Let w ∈ V, Z ⊆ V, s ≥ 1, L_t = {x ∈ Z : d(w,x) = t}, L_s ≠ ∅. Suppose there is U ⊆ V∖Z such that vertices of Z adjacent to U have distance > s from w, vertices of Z adjacent to V∖(Z∪U) have distance < s, and there is no arc between U and V∖(Z∪U). Put X = U ∪ {x ∈ Z : d(w,x) ≥ s}.

*Claim.* |L_{s−1}|+|L_s|+|L_{s+1}| ≥ N. If equality holds, then L_s is a clique, there is no arc between X∖L_s and V∖X, and every component of V∖L_s has a neighbour of every vertex of L_s.

Arcs into X go from L_{s−1} to L_s, so there are at most |L_{s−1}||L_s| of them, and equally many leave X by the Eulerian condition. Arcs from L_s inside X end in L_s ∪ L_{s+1}. Hence δ|L_s| ≤ |L_{s−1}||L_s| + |L_s|(|L_s|+|L_{s+1}|−1). In case of equality all these estimates are equalities: all arcs L_{s−1}→L_s, L_s→L_{s+1} and inside L_s are present, and all arcs leaving X start in L_s. As D is strong, a component of V∖L_s outside X sends an arc to L_s, necessarily from L_{s−1}, whose vertices send arcs to all of L_s. A component inside X receives an arc from L_s, necessarily at L_{s+1}, whose vertices receive arcs from all of L_s.

If the triple inequality with bound M holds for all s in a set S of levels ≥ 1, summing gives M|S| ≤ 3·(number of vertices used).

**Pieces.** Call X a *piece* with gate K if K is a clique, X∩K = ∅ and all neighbours of X outside X lie in K. A geodesic between two vertices outside X avoids X (otherwise replace the part between its passages through K by a single arc). K meets at most two levels from any w. So the claim yields:

* (a) if u ∈ K, w ∈ X, d(u,w) ≥ g, then N(g−3) ≤ 3·#{x ∈ X : d(u,x) ≤ g}; the same holds with all arcs reversed;
* (b) if w,z ∈ X and d(w,z) ≥ g, then N(g−5) ≤ 3|X|. With X = V, K = ∅: N(k−5) ≤ 3n, i.e. D₀ ≤ k+5N.

### 2. Cuts
A *cut* is a clique K such that every component of V∖K has a neighbour of every vertex of K. (K = ∅ is allowed; it has one component.)

Fix an integer t ≥ 1 with **2t ≤ D₀ − 24N**. An ordered pair (w,z) is *bad* if d(w,z) > k−t. It is *uncrossed* by K if w,z lie in the same component of V∖K.

**Proposition A.** Some cut K leaves no bad pair uncrossed.

Suppose not. Then every cut K has a component containing an uncrossed bad pair, and it has only one: two such components would give 2N(k−t−4) ≤ 3n = k(N+1) − D₀ by (b), and with 2t ≤ D₀−24N this gives (N−1)(k−D₀)+24N²−8N ≤ 0, contradicting D₀ ≤ k+5N. Call this component big, and let Sm(K) be the union of the other components.

*Nesting.* If K ≠ K' are cuts with Sm(K), Sm(K') nonempty, then Sm(K) ⊊ Sm(K'), or Sm(K') ⊊ Sm(K), or Sm(K) is disjoint from Sm(K')∪K' and Sm(K') is disjoint from Sm(K)∪K.
Let u' ∈ K'∖K. As K' is a clique, K'∖K lies in one component of V∖K. A component Y of V∖K not containing u' misses K', so it is connected in V∖K'; as Y has neighbours of every vertex of K, it is joined in V∖K' to every u ∈ K∖K'. Also K∖K' ≠ ∅: otherwise K ⊆ K', and the component of V∖K' containing Y has a neighbour u', which would join Y to u' in V∖K. So both differences are nonempty (V∖K and V∖K' each have at least two components); take u ∈ K∖K'.
If u' ∈ Sm(K), the big component of K misses u', so its bad pair is uncrossed by K' and lies with u in the big component of K'. Then a vertex y ∈ Sm(K') is not joined to u in V∖K', so it is joined to u' in V∖K; hence Sm(K') ⊆ Sm(K), strictly because u' ∉ Sm(K'). The case u ∈ Sm(K') is symmetric. Otherwise u' and u are in the big components; then K'∩Sm(K) = ∅ = K∩Sm(K'), and y ∈ Sm(K) is joined in V∖K' to u, so y ∉ Sm(K').

*Branches.* Let M be the set of vertices in no Sm(K). Every vertex outside M is in Sm(K) for some cut K with Sm(K) inclusion-maximal; let the branches be the components X of Sm(K) for these maximal K, with gate K. By nesting, different branches are disjoint, and all gates are contained in M. A branch is a piece. Let α(X) be the maximum of d(u,x), d(x,u) over u ∈ K, x ∈ X. By (a), 3|X| ≥ N(α(X)−3). No bad pair lies inside one branch.

Let X₁, X₂, X₃ be the branches of largest depth, α₁ ≥ α₂ ≥ α₃ (use empty branches of depth 0 if there are fewer), and let μ be the maximum of d(x,x') over x,x' ∈ M, attained at x,x'.

* k ≤ α₁+α₂+μ: (v,y) is bad, so its ends lie in different branches or in M; go through the gates.
* k−t+1 ≤ α₂+α₃+μ: if X₁ is a real branch with gate K₁, some bad pair lies in the big component of K₁, hence avoids X₁. Otherwise use (v,y).
* 3|V∖(X₁∪X₂∪X₃)| ≥ (N+1)(μ−7): take Z = V∖(X₁∪X₂∪X₃) and levels from x. For 1 ≤ s ≤ μ−1, except at most 6 values of s for which L_s meets a gate K_i, step 1 applies with U the union of those X_i whose gate is above level s. If the triple were ≤ N, then L_s would be a cut separating x from x'. At most one of x, x' is in its big component, so the other is in Sm(L_s), contradicting x,x' ∈ M.

Adding the masses, D₀ ≤ (N+1)(k−μ) − N(α₁+α₂+α₃) + 16N + 7. Subtracting 2t ≥ 2(k+1−α₂−α₃−μ) and using k−μ ≤ α₁+α₂,

D₀ − 2t ≤ −α₁ + α₂ − (N−2)α₃ + 16N + 5 ≤ 16N+5 < 24N,

a contradiction. ∎

### 3. Many vertices of small eccentricity
**Proposition B.** For t as above let G_t = {w : ecc(w) ≤ k−t}. Then 3|G_t| ≥ k(N−1) + D₀ − 2tN − 13N.

Take K from Proposition A. K ≠ ∅, because (v,y) is bad. Fix u₀ ∈ K. Let y₁ ∉ K maximise q₁ = d(u₀,y₁), let A be the component of y₁ in V∖K, B = V∖(K∪A), and q_B = max_{x∈B} d(u₀,x) (0 if B is empty). Both A and B are pieces with gate K. Put q' = max(q_B,1). As every bad pair is crossed or meets K, the triangle inequality through u₀ gives

* w ∈ A and d(w,u₀) ≤ k−t−q' imply w ∈ G_t;
* w ∈ B and d(w,u₀) ≤ k−t−q₁ imply w ∈ G_t.

By (a) with arcs reversed, either 3|A∩G_t| ≥ N(k−t−q'−3) or A ⊆ G_t; either 3|B∩G_t| ≥ N(k−t−q₁−3) or B ⊆ G_t. Also 3|A| ≥ N(q₁−3) and 3|B| ≥ N(q_B−3).

* Both first alternatives: 3|G_t| ≥ N(2k−2t−q₁−q'−6), and N(q₁+q_B−6) ≤ 3n = k(N+1)−D₀ gives the claim.
* Exactly one first alternative: 3|G_t| ≥ N(k−t−7), which is enough because D₀ ≤ k+5N.
* A∪B ⊆ G_t: v ∉ G_t, so v ∈ K and k ≤ 1+q₁, whence 3|G_t| ≥ 3|A| ≥ N(k−4), which is enough. ∎

### 4. Summation
If D₀ < 1000N then every ecc(w) ≤ k = (3n+D₀)/(N+1) < 3n/(N+1)+1000. Let D₀ ≥ 1000N and H = ⌊(D₀−24N)/2⌋. Then S := Σ_w (k−ecc(w)) ≥ Σ_{t=1}^{H} |G_t|, so by Proposition B

3S ≥ H(k(N−1)+D₀−13N) − N·H(H+1) ≥ (D₀/2)(k(N−1) + D₀ − ND₀/2) − 30N²k.

The conclusion is equivalent to 3S(N+1) ≥ (k(N+1)−D₀)(D₀ − 1000(N+1)).

* N = 3 (δ = 2): the main terms agree exactly, both being 4kD₀ − D₀²; the rest is 14920k − 4000D₀ ≥ 0, true as D₀ ≤ 2k.
* N ≥ 4: the main terms differ by at least D₀(kN(N+1)/20 − (5/4)N²(N+1)), which for D₀ ≥ 1000N, k ≥ 995N exceeds the error 30N²k(N+1).

Hence Σ ecc(w) = nk − S ≤ n(3n/(N+1) + 1000), i.e. avec(D) ≤ 3n/(δ+2) + 1000. ∎

## Verification
`solution.lean` contains the definitions (Mathlib's `Digraph`, directed walks, distance, degrees, `ecc`, `avec`), `Statement` and the full proof without `sorry`. The minimum degree there is min_v min(deg^+ v, deg^- v), as in the paper's Preliminaries. No separate numerical experiments were made; every step above is checked in Lean.

## Prior art and remaining uncertainty
* The public repositories lefttosolve2/open-math-agents and "lts" have a statement file for arXiv:2611.12951. It covers only the paper's Theorems 1, 2 and the sharpness constructions, not Conjecture 4.1.
* the-omega-institute/trureturing refutes a *different* conjecture of Osaye, on average eccentricity of tournaments.
* Web searches found no solution. Zenodo, the Palomar registry and Semantic Scholar could not be opened, and some GitHub searches failed on rate limits, so an earlier independent solution cannot be excluded.

## Correction (December 25, 2026): not first

Written proof in the repository FlareZ123/sniper, 12 December 2026 (by AI agents, not in Lean): https://github.com/FlareZ123/sniper/blob/main/problems/eulerian-average-eccentricity/im-results/maximal-separator-conjecture41-agent37.md

Our work was found independently and is checked in Lean, but it is not the first.

## References
1. F. J. Osaye, On the average eccentricity of Eulerian and bipartite Eulerian digraphs, arXiv:2611.12951.
2. P. Dankelmann, On average distance in tournaments and Eulerian digraphs, Discrete Appl. Math. 266 (2019), 38–47 (origin of the layer estimate; cited via [1], not read).
3. P. Dankelmann, W. Goddard, C. S. Swart, The average eccentricity of a graph and its subgraphs, Util. Math. (cited via [1], not read).
