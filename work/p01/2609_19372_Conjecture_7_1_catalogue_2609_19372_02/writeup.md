# The maximal phylogenetic density tends to 1 (arXiv:2609.19372, Conjecture 7.1)

**Source.** F. Ashworth, O. Clarke, J. Giansiracusa, J. Jones, J. Quijas-Aceves, Y. Ren,
*The phylogenetic rank of a graph*, arXiv:2609.19372, Conjecture 7.1.

**Statement.** For a finite connected simple graph G with shortest-path metric d_G, r(G) is the least k
such that (V(G), d_G) embeds isometrically into a product of k metric trees (trees with positive edge
lengths) with the supremum metric, and rho(G) = r(G)/|V(G)|. Conjecture 7.1:
lim_{n→∞} max_{|V(G)|=n} rho(G) = 1.

**Verdict.** True. Proved below, and formalised in `solution.lean` (Lean 4 with Mathlib, accepted by the
checker, id `own_arXiv_2609_19372_Conjecture_7_1_2a006b8d`, axioms propext, Classical.choice, Quot.sound).
The proof gives more: max r(G) ≥ n − O(n^{3/4}) (this rate is proved here in prose, not in the Lean file).

## Proof

The upper bound rho(G) ≤ 1 is Proposition 2.7 of the paper (path maps). For the lower bound, call a
relation *C4-free* if any two distinct vertices have at most one common neighbour.

**Step 1 (one tree covers a star and at most one more edge).** Let H be a C4-free graph on V, and δ the
pullback to V of a tree metric, with δ ≤ 2, such that δ(x,y) = 2 implies xy ∈ E(H). Then there are a vertex
s and a pair {a,d} such that every pair xy with δ(x,y) = 2 contains s or equals {a,d}.

*Proof.* Any two pairs ab, cd at distance 2 share a point: by the four-point condition
4 = δ(a,b)+δ(c,d) ≤ max(δ(a,c)+δ(b,d), δ(a,d)+δ(b,c)), so, as δ ≤ 2, either δ(a,c)=δ(b,d)=2 or
δ(a,d)=δ(b,c)=2. In the first case b and c are common H-neighbours of a and d, so a=d or b=c. In the second
b and d are common neighbours of a and c, so a=c or b=d.
If there is no pair at distance 2 there is nothing to prove. Otherwise take such a pair ab. If all pairs
contain a, put s=a. If not, some pair avoids a; it meets ab, so it is bd with d ≠ a. A pair avoiding
b must meet ab and bd, so it is {a,d}. Put s=b. ∎

**Step 2 (the graph).** Let p be a prime and define on F_p² the symmetric relation
(a,b) ~ (c,d) ⇔ b + d = ac. Each vertex x has exactly p solutions y of x ~ y (c is free and determines d).
Two distinct vertices (a,b), (a',b') have at most one common neighbour: subtracting the equations of two
common neighbours (c,d), (c',d') gives (a−a')(c−c')=0; if a=a' then b=b', and if c=c' then d=d'.

*Mixing.* For U ⊂ F_p², u=|U|, let r(y) = #{x∈U : x~y} and E(U) = Σ_{y∈U} r(y). Then Σ_y r(y) = pu and
Σ_y r(y)² = Σ_{x,x'∈U} #{y : x~y, x'~y} ≤ pu + u². So Σ_y (r(y) − u/p)² ≤ pu + u² − 2u² + u² = pu, and by
Cauchy–Schwarz |E(U) − u²/p| ≤ √(u·pu) = u√p.

For large n take, by Bertrand's postulate, a prime p with ⌊√n⌋ < p ≤ 2⌊√n⌋; then n ≤ p² ≤ 16n. Identify
{1,…,n} with an n-element subset of F_p². Let H be the graph of the pairs x≠y with x~y, and G its complement.

**Step 3 (G has diameter ≤ 2).** For large n we have 2p+2 < n, so for all x,y some z lies outside
{x,y} and outside both neighbourhoods; z is G-adjacent to x and y. So G is connected, d_G ≤ 2, and
d_G(x,y)=2 exactly for the edges xy of H.

**Step 4 (counting).** Suppose d_G = max(δ_1,…,δ_k) with pulled-back tree metrics δ_i, where k ≤ n.
Each δ_i satisfies the hypotheses of Step 1; let s_i, {a_i,d_i} be as there. Let U be the set of vertices
different from all s_i, so u=|U| ≥ n−k. Every edge xy of H inside U has δ_i(x,y)=2 for some i, and avoids
s_i, so it is {a_i,d_i}. Hence H has at most k edges in U, and counting ordered pairs with the loops
x~x gives E(U) ≤ u + 2k ≤ u + 2n. With Step 2, u²/p ≤ u√p + u + 2n, that is

  u/p ≤ √p + 1 + 2n/u.   (*)

If k < (1−ε)n then u > εn, the left side of (*) is > εn/p ≥ εp/16, and the right side is
< √p + 1 + 2/ε. This is false for p large in terms of ε. So r(G) ≥ (1−ε)n for all n ≥ N(ε). With
rho ≤ 1 this proves the conjecture. ∎

**Rate.** By (*), u ≤ p^{3/2} + p + 2np/u with p ≤ 4√n. If u ≥ C n^{3/4}, the right side is at most
(8 + 4 + 8/C) n^{3/4}, which is impossible for C = 13. So r(G) ≥ n − 13 n^{3/4} for all large n.

## The formal statement

`Swarm.Statement` in `solution.lean` defines finite metric trees (finite graph-theoretic tree with positive
edge lengths; distance = total length of the unique path), isometric embedding into a product of k of them
with the supremum metric, r(G) as the least such k, rho, and the limit over n of the supremum of rho over
connected graphs on `Fin n`. Two conventions to compare with the paper:

* The paper sends vertices of G to arbitrary points of a tree, including interior points of edges. The formal
  definition sends them to vertices of the tree. This is equivalent: subdividing an edge at the finitely many
  image points turns them into vertices and leaves the metric space unchanged. This equivalence is
  explained in the docstring and is not itself formalised.
* The supremum runs over a finite nonempty set for n ≥ 1, so it is the maximum. The value at n = 0 is
  irrelevant to the limit.

## Relation to earlier work

The idea of using graphs with no 4-cycle and small independence number is due to K. Ball, who used it to show
that some n-point metric spaces need n − o(n) coordinates in l_∞; the graphs are credited to Alon, k = O(n^{3/4}),
with Spencer's argument giving O(n^{2/3} log n). I know this from the introduction of Petrov, Stolyarov and
Zatitskiy (arXiv:0903.4355); I did not see Ball's paper. Lower bounds for l_∞ do not directly give lower bounds
for products of trees, since a tree can cover more than a line. Step 1 replaces the argument for lines.
The outline of the proof (diameter two, C4-free complement, polarity graphs) was supplied in the task brief.

## What was not checked

* Prior art: no proof was found by web search, by GitHub search, or in a clone of the main branch of
  the-omega-institute/trureturing. That project has an open preregistration of this conjecture (issue 13327,
  2026-10-05) whose text could not be opened. Zenodo, the Palomar registry and Semantic Scholar were unreachable.
* No separate numerical experiments were run; the argument rests on the proof and its Lean verification.
  The explicit rate n − 13 n^{3/4} is not formalised.

## References

1. arXiv:2609.19372 (source; read in text form).
2. F. Petrov, D. Stolyarov, P. Zatitskiy, *On embeddings of finite metric spaces in l_∞^n*, arXiv:0903.4355 (introduction read).
3. K. Ball, *Isometric embedding in l_p-spaces*, European J. Combin. 11 (1990) (not seen; cited after 2).
4. P. Buneman, *A note on the metric properties of trees*, J. Combin. Theory Ser. B 17 (1974) (not seen; four-point condition, proved in the Lean file).
