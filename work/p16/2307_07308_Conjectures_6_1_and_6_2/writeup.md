# Conjectures 6.1 and 6.2 of arXiv:2307.07308 are false (d = 6, n = 15)

**Source.** G. Exoo, T. Kolokolnikov, J. Janssen, T. Salamon, *Attainable bounds for algebraic
connectivity and maximally-connected regular graphs*, arXiv:2307.07308, Section 6
(J. Graph Theory 107 (2024), 522-549; only the arXiv version was read).

**Definitions.** AC(G) is the second smallest Laplacian eigenvalue. For a d-regular graph,
AC = d - λ₂, where λ₂ is the second largest adjacency eigenvalue.

- *Conjecture 6.1.* For a fixed degree d and order n, the graph with maximum possible AC has the
  maximum possible girth.
- *Conjecture 6.2.* Let f(g; d, n) be the maximum possible AC among the graphs of given degree d,
  order n and girth g. Then f(g; d, n) is an increasing function of g.

The paper motivates them by complete lists of cubic and quartic graphs of small order, but states
them for all d and n.

**Verdict.** Both are false as stated. For d = 6, n = 15 the maximum girth is 4, while
f(3; 6, 15) ≥ 5 > (15 - 3√5)/2 = 4.1459 = f(4; 6, 15).
This does not refute them for d = 3 or d = 4, the degrees that motivated them.

## Proof

**Girth 3.** Let W be the graph on the 2-subsets of a 6-set, adjacent when disjoint (the
collinearity graph of GQ(2,2)). It is strongly regular with parameters (15,6,1,3): two disjoint
pairs have 1 common neighbour, two distinct meeting pairs have 3. So
A² = 6I + A + 3(J - I - A) = 3I - 2A + 3J, and on vectors orthogonal to 1, (A - I)(A + 3I) = 0.
Hence λ₂ = 1 and AC(W) = 5. W has triangles (12, 34, 56).

**Girth at least 4.** Let G be triangle-free and 6-regular on 15 vertices.

1. *G has a closed 5-walk c₀c₁c₂c₃c₄.* Suppose not. Take an edge uw. Let S and T be the sets of
   vertices having a common neighbour with w and with u respectively (w ∈ S, u ∈ T).
   - S ∩ T = ∅: from x~y~w and x~z~u we get the closed walk x y w u z.
   - S is independent: from x~x', x~y~w, x'~y'~w we get the closed walk x y w y' x'. Likewise T.
   - S ∪ T is everything: N(u) and N(w) are disjoint (no triangle), 12 vertices in all. If x is in
     neither S nor T, then N(x) misses N(u) ∪ N(w), giving 18 > 15 vertices.

   So G is bipartite with parts S, T, and 6|S| = 6|T|. Then 15 = 2|S|, a contradiction.
2. *Types.* A vertex v is not adjacent to both cᵢ and cᵢ₊₁ (no triangle), so it is adjacent to cᵢ
   for at most 2 of the 5 indices i. The total count is Σ deg(cᵢ) = 30 = 2·15, so every v is adjacent
   for exactly 2 indices, and they are non-consecutive: t+1 and t-1 for a unique t = t(v) in Z/5.
3. *Structure.* Let Vᵢ be the vertices of type i. Then N(cᵢ) = Vᵢ₋₁ ∪ Vᵢ₊₁, so
   |Vᵢ₋₁| + |Vᵢ₊₁| = 6 for all i, and since 5 is odd, |Vᵢ| = 3 for all i. If u and v have types
   equal or differing by ±2, they have a common neighbour among the cⱼ, so they are not adjacent.
   Hence N(v) ⊆ V_{t(v)-1} ∪ V_{t(v)+1}, a set of 6 vertices, so equality holds: G is the blow-up
   C₅[3K₁].
4. *Its AC.* The adjacency eigenvalues are 3·2cos(2πj/5) and 0, so λ₂ = 3(√5-1)/2 and
   AC(G) = (15-3√5)/2 = 4.1459. Without irrational numbers: the vector x(v) = w(t(v)) with
   w = (2,1,-2,-2,1) has sum 0, |x|² = 42 and xᵀLx = 252 - 72 = 180, so AC(G) ≤ 180/42 < 5.

The blow-up exists and has girth 4, so 4 is the maximum girth and f(4; 6, 15) = 4.1459. (A 6-regular
graph of girth at least 5 has at least 37 vertices; step 3 also shows it.)

**Conclusion.** A graph of maximum AC has AC ≥ 5, so it contains a triangle, while the maximum girth
is 4: Conjecture 6.1 fails. Also f(3; 6, 15) ≥ 5 > f(4; 6, 15): Conjecture 6.2 fails, even with
"increasing" read weakly. W and the blow-up are connected, so requiring connected graphs changes
nothing. ∎

## An infinite family (not formalized)

For every **odd** t, d = 6t and n = 15t is also a counterexample. Blowing up W by independent sets of
size t gives AC = 5t with girth 3. Steps 1-3 hold verbatim with 6, 15, 3 replaced by 6t, 15t, 3t
(18t > 15t; 5·6t = 2·15t; 15t is odd), so every triangle-free 6t-regular graph on 15t vertices is
C₅[3t K₁], with AC = t(15-3√5)/2 ≈ 4.146t. The oddness of t is needed: for even t there are bipartite
6t-regular graphs on 15t vertices, and step 1 fails. So the conjectures fail for infinitely many
degrees, always here with n = 5d/2.

## Verification

- `solution.lean`: Lean 4 / Mathlib proof of `¬ (Conjecture61 ∨ Conjecture62)`, i.e. that both
  conjectures are false. Accepted by the project checker, id
  `own_arXiv_2307_07308_Conjectures_6_1_and_6_709ea9db`; axioms propext, Classical.choice, Quot.sound.
  AC is defined there as entry n-2 of the decreasing list of Laplacian eigenvalues, girth is Mathlib's
  `egirth`, and the graphs range over all d-regular graphs on n labelled vertices.
- `verify.py`: numerical check of degrees, girths and AC of the two graphs and their blow-ups, t = 1..4.

## What remains open or uncertain

- Not addressed: d = 3, d = 4, and n large compared with d. We do not claim that (6, 15) is the smallest
  counterexample.
- Prior art: no earlier disproof was found by web search or on GitHub. Zenodo, the Palomar registry and
  Semantic Scholar citation data could not be opened. arXiv:2512.09680, which uses the source paper, was
  only searched for "girth" and "conjecture"; the Kolokolnikov conjecture it proves is Conjecture 4.5 of a
  2015 paper on cubic graphs of order 2^(d+1)-2, not one of these.
- Step 3 is the equality case of a classical theorem of Andrásfai (triangle-free graphs of minimum degree
  2n/5); the proof above is self-contained.

## References

1. arXiv:2307.07308 (source).
2. B. Andrásfai, P. Erdős, V. T. Sós, On the connection between chromatic number, maximal clique and
   minimal degree of a graph, Discrete Math. 8 (1974), 205-218 (background, cited from memory).
3. arXiv:2212.03912, Counterexample to a Boesch's Conjecture (a maximum-girth conjecture for network
   reliability; a different statement).
