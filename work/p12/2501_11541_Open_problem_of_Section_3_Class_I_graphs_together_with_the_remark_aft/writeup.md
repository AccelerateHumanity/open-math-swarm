# The mild hill-climbing walk with Δ colours can be trapped on Class I graphs

**Source.** L. De Meyer, F. Kardoš, A. Lagoutte, G. Perarnau, *An algorithmic Vizing's theorem: toward efficient
edge-coloring sampling with an optimal number of colors*, arXiv:2501.11541v1: remark after Theorem 1.1 and Section 3,
paragraph "Class I graphs".

**Question.** G is a finite simple graph with maximum degree Δ and χ'(G) = Δ. For a (not necessarily proper) edge-colouring
σ : E(G) → {1,…,Δ} let ψ(σ) = Σ_v Σ_α C(d_{σ,α}(v), 2). The walk moves to a uniformly random colouring that differs from σ on
exactly one edge and has potential at most ψ(σ), and it stops at a proper colouring. Does it almost surely reach a
proper colouring from every starting colouring?

**Answer.** No. There is a counterexample with 8 vertices, 10 edges and Δ = 3 (Theorem 1), and for every Δ ≥ 3 there
is a connected Δ-regular one (Theorem 2). For Δ ≤ 2 the answer is yes (Proposition 3). The case of complete graphs K_{2n}
(conjecture of Dotan, Linial and Peled) is **not** settled by this and remains open.

Theorem 1 is formalised in `solution.lean` in the probabilistic form (the probability of having reached a proper
colouring within t steps does not tend to 1). Theorem 2 and Proposition 3 are proved here only on paper.

## 1. Eight vertices

Let H have the triangle 0 1 2, the path 6–3–4–5–7 and the edges 03, 14, 25. Vertices 0,…,5 have degree 3; 6 and 7
are leaves. H is of Class I: colour 01, 25, 34 with 2, colour 12, 03, 45 with 0, and colour 02, 14, 36, 57 with 1.

For i ∈ {0,1,2} and a ∈ {0,1} let σ_{i,a} be the colouring

- 03, 14, 25 have colour 2; 63 and 45 have colour 0; 34 and 57 have colour 1;
- the two triangle edges at i have colour a, and the third triangle edge has colour 1−a.

**Theorem 1.** ψ(σ_{i,a}) = 1, and every non-increasing single-edge recolouring of one of these six colourings gives
another one of them. So the walk started at any of them never reaches a proper colouring.

*Proof.* In σ = σ_{i,a} the vertex i sees a, a, 2 (it misses b = 1−a), and each other vertex of degree 3 sees each colour
once. Hence ψ = 1. Recolour an edge xy from p to q ≠ p. The potential changes by

  d_q(x) + d_q(y) − (d_p(x) − 1) − (d_p(y) − 1).   (*)

- Neither end is i. Then d_p = 1 at both ends, and at least one end has degree 3 (every edge of H has such an end), so
  d_q = 1 there. The change is at least 1.
- x = i and the edge is the one of colour 2. Here y is one of 3, 4, 5, where d_q(y) = 1, and d_p = 1 at both ends. The
  change is at least 1.
- x = i and p = a. Then y is another triangle vertex, d_q(y) = 1 and d_p(y) = 1. The change is
  d_q(i) + 1 − 1 = d_q(i), which is 1 for q = 2 and 0 for q = b. In the last case y now sees b twice and the
  triangle edge opposite to y has colour a = 1−b, so the new colouring is σ_{y,b}. ∎

With the 6 permutations of the colours this gives 36 trapped colourings. The exhaustive search below shows that these are
all of them for H, out of 3^10 = 59049. So the walk also fails with probability at least 36/59049 from a uniformly random start.

## 2. Regular examples for every Δ ≥ 3

**Lemma.** Let G be Δ-regular, Δ ≥ 3, with E(G) partitioned into perfect matchings E_c (c ∈ C, |C| = Δ−2) and a 2-factor F
which has at least one odd cycle, and suppose no edge of G joins two different odd cycles of F. Let a, b be the two further
colours. Let S be the set of colourings that give colour c to E_c for all c ∈ C, use only a and b on F, are proper on each even
cycle of F, and on each odd cycle of F have exactly one vertex whose two F-edges have equal colour. Then S is nonempty,
contains no proper colouring, and is closed under non-increasing single-edge recolourings.

*Proof.* Nonemptiness and non-properness are clear. Take σ ∈ S and call the special vertices, one on each odd cycle, *vees*.
A vee sees one of a, b twice and the other not at all, and sees each c ∈ C once. A vertex that is not a vee sees each colour once.
Two vees lie on different odd cycles, so they are not adjacent. Recolour xy from p to q and use (*).

- Neither end is a vee: the change is 2.
- x is a vee and y is not. Then y contributes d_q(y) − (d_p(y) − 1) = 1.
  If p ∈ C, then x contributes d_q(x) ≥ 0, so the potential increases.
  If p is the colour seen twice by x, then x contributes d_q(x) − 1, which is 0 if q ∈ C (so the potential increases) and −1 if q is
  the missing colour. In this last case the change is 0. The edge lies in F, x is no longer a vee, and y (on the same odd cycle)
  now sees q twice and p not at all. The new colouring is in S. ∎

**Theorem 2.** For every Δ ≥ 3 there is a connected Δ-regular Class I graph with a Δ-edge-colouring from which no proper
Δ-edge-colouring can be reached by non-increasing single-edge recolourings.

*Proof.* Δ = 3. Let R be the 3-cube with two antipodal vertices replaced by triangles: a 6-cycle h_0…h_5 and two triangles
T, T', where the vertices of T are matched to h_0, h_2, h_4 and those of T' to h_1, h_3, h_5. It is connected and
cubic with 12 vertices. It is of Class I, because a proper 3-edge-colouring of the bipartite cubic cube extends to the triangles (give each
triangle edge the colour of the outer edge at the opposite vertex). Let E_c be the six edges between the triangles and the
6-cycle. The rest is a 2-factor whose odd cycles are T and T', and no edge joins them. The Lemma applies.

Δ > 3. Put t = Δ−3 and G = R □ K_{t,t}. It is connected and Δ-regular. A proper 3-edge-colouring π of R (colours a, b, c) on every
copy of R, with a proper t-edge-colouring of K_{t,t} in t new colours on every copy of K_{t,t}, is a proper Δ-edge-colouring, so G is
of Class I. Now fix one copy R_0 of R. On R_0 let E_c be as in the case Δ = 3; on the other copies of R take
for E_c the edges with π = c. The t new colours give t further perfect matchings. The remaining edges form a 2-factor F. In the
copies other than R_0 its cycles alternate between the π-colours a and b, so they are even. Its only odd cycles are
the triangles T and T' of R_0, and no edge of G joins them. The Lemma applies. ∎

**Remark on K_{2n}.** In a complete graph any two odd cycles are joined by an edge, so the Lemma, which needs an even number of
pairwise non-adjacent odd cycles, gives nothing. The conjecture for K_{2n} is untouched.

## 3. Δ ≤ 2

**Proposition 3.** If G is of Class I with Δ ≤ 2, every Δ-edge-colouring can be brought to a proper one by non-increasing single-edge
recolourings.

*Proof.* For Δ ≤ 1 every colouring is proper. Let Δ = 2. The components are paths and even cycles, and they can be treated
separately. ψ is the number of vertices of degree 2 whose two edges have the same colour (call them bad). Recolouring an edge changes
the status of each of its ends of degree 2. So a bad vertex can be moved along an edge to a neighbour of degree 2 that is
not bad (ψ unchanged); it disappears if the neighbour is a leaf, and both disappear if the neighbour is bad. On a path push a
bad vertex to the nearest end. On an even cycle the number of colour changes around the cycle is even, so
the number of bad vertices is even; if there is one there is another, and moving one towards the next one removes both. ∎

## 4. Computations

- `search.cpp` reads graph6 lines, takes k = Δ, and runs a reverse search from all proper colourings over all k^m colourings. It reports every
  Class I graph with a colouring that cannot reach a proper one.
- Connected graphs with Δ ≤ 3 (nauty `geng -c -D3`): no trap for n ≤ 7. For n = 8 exactly two of the 187 Class I graphs have traps:
  H (graph6 `GCQeag`, 36 trapped colourings) and H plus the edge 67 (`GCpd``o`, 36 trapped colourings). For n = 9 there are nine such graphs.
  So 8 vertices is the least order of a counterexample with Δ = 3. No claim is made for Δ ≥ 4 on fewer than 8 vertices.
- Connected graphs on at most 5 vertices, any Δ: no trap. (Dense graphs on 6 or 7 vertices were not completed.)
- Bipartite connected graphs with Δ ≤ 3 and n = 6,…,10: no trap (two graphs with 15 edges, n = 10, were skipped for size).
  All examples in this note contain odd cycles, and whether bipartite graphs can have traps is left open here.
- The cubic graph R: the reverse search over all 3^18 colourings finds exactly 216 = 36·6 trapped colourings, namely those of the Lemma.
- `verify.py` is an independent forward search. It confirms the closure of the trapped sets: 6 colourings for H, and 36
  for R, R □ K_{1,1} (Δ = 4) and R □ K_{2,2} (Δ = 5).

## 5. Lean

`solution.lean` defines the potential, properness (through the line graph), the transition matrix of the walk and the probability of
being at a proper colouring after t steps (proper colourings are absorbing). `Statement` says that for every finite Class I graph and every starting
Δ-edge-colouring this probability tends to 1. `solution : ¬ Statement` was accepted by the checker (axioms propext,
Classical.choice, Quot.sound).

## 6. What was and was not checked

- Prior art: our tracker lookup and web searches found no answer for k = Δ on general Class I graphs. J. Calatayud and M. Jornet, *On the convergence of the mild
  random walk algorithm to generate random one-factorizations of complete graphs* (J. Discrete Math. Sci. Cryptogr.; seen only in search extracts),
  prove convergence for K_4 and K_6. Semantic Scholar, Zenodo and the Palomar registry could not be opened, some GitHub searches hit a rate limit,
  and the journal version of the source (Discrete Mathematics, 2026, according to a search extract) was not read.
- The paper asks a question and does not conjecture a positive answer.

## References

- arXiv:2501.11541 (source).
- M. Dotan, N. Linial (and Y. Peled), *Efficient generation of one-factorizations through hill climbing*, arXiv:1707.00477.
