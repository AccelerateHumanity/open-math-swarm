# The minimum growth rate in D(H23) is rho(H23)

**Source.** S. Hoory, *On the Girth of Graph Lifts*, arXiv:2401.01238 (v3 read), Section 6, Conjecture 2:
"The minimal possible ρ for a graph in D(H23) is ρ(H23)." The same question is in I. Eisner, S. Hoory,
*Entropy and the growth rate of universal covering trees*, arXiv:2410.10337 (v4), Section 6, item 3.

**Verdict.** True. A complete proof is below; the statement and proof are also accepted in Lean 4
(`solution.lean`, id `own_arXiv_2401_01238_Section_6_Conjecture_b8f6ee23`, standard axioms only).
The search for a counterexample (route A) led to the proof instead.

## Statement

Graphs are finite, with multiple edges, whole-loops and half-loops allowed; a half-loop is a single directed
edge e = e⁻¹ and counts once in the degree. D(H23) is the set of connected graphs with half of the vertices
of degree 2 and half of degree 3. B is the non-backtracking matrix on directed edges, B(f,e) = 1 iff
head(f) = tail(e) and e ≠ f⁻¹, and ρ(G) is its spectral radius, which is the growth rate of the universal
cover (Corollary 2.5 of the paper). H23 has a degree 2 vertex joined by two edges to a degree 3 vertex that
carries a half-loop.

**Theorem.** If G is in D(H23) then ρ(G) ≥ ρ(H23) = ρ₀ = 1.52137..., the real root of x³ = x + 2. Equality
holds iff every degree 2 vertex has only degree 3 neighbours and every degree 3 vertex has exactly one
directed edge to a degree 3 vertex, that is, iff G is a lift of H23.

## Proof

Put z = 1/ρ₀, so 0 < z < 1 and 2z³ + z² = 1. For u ≥ 0 and x ∈ R^V let

  F(u,x) = Σ_v x_v² (1 + u²(d_v − 1)) − u Σ_e x_tail(e) x_head(e)   (e over directed edges),

the quadratic form of the symmetric matrix Q(u) = I − uA + u²(D − I).

**Step 1: a kernel vector gives an eigenvalue.** Let 0 < u < 1, y ≠ 0, Q(u)y = 0. Put
g(e) = y_head(e) − u y_tail(e). For f from a to b,

  (Bg)(f) = Σ_{tail(e)=b} g(e) − g(f⁻¹) = [(Ay)_b − u d_b y_b] − [y_a − u y_b],

and u(Ay)_b = y_b(1 + u²(d_b − 1)), so (Bg)(f) = y_b/u − y_a = g(f)/u. If g = 0, then applying
y_head = u y_tail to e and e⁻¹ gives y = u²y at every vertex, so y = 0, a contradiction.
Hence 1/u is an eigenvalue of B and ρ(G) ≥ 1/u.

**Step 2: a nonpositive value is enough.** Suppose F(z,x) ≤ 0 for some x ≠ 0. The set of (u,y) with
u ∈ [0,z], |y| = 1, F(u,y) ≤ 0 is compact and nonempty; take a point with u least. As F(0,y) = |y|² = 1,
u > 0. For s < u the form F(s,·) is positive on nonzero vectors, so by continuity F(u,·) ≥ 0. Thus
F(u,y) = 0 is the minimum of a positive semidefinite form, and Q(u)y = 0. By Step 1,
ρ(G) ≥ 1/u ≥ 1/z = ρ₀.

**Step 3: the test vector.** Let n be the number of vertices of each degree. Let x = 1 on degree 3 and
x = c := 2z/(1+z²) on degree 2. Let m be the number of directed edges with both ends of degree 2. Counting
directed edges by tail: 2n − m go from degree 2 to degree 3, equally many go back, and
3n − (2n − m) = n + m join degree 3 to degree 3. Hence

  Σ_e x_tail x_head = (n + m) + 2c(2n − m) + c²m = n(1 + 4c) + m(1 − c)²,

  F(z,x) = n[1 + 2z² + c²(1 + z²) − z(1 + 4c)] − z m (1 − c)².

Using c(1 + z²) = 2z, the bracket times (1 + z²) is
(1 + 2z² − z)(1 + z²) − 4z² = (z − 1)(2z³ + z² − 1) = 0.
So F(z,x) = −z m (1 − c)² ≤ 0, and Step 2 gives ρ(G) ≥ ρ₀.

**Step 4: H23.** With r = 1/z, the positive left weights 2z on the half-loop, r on both edges
(degree 3 → degree 2) and 1 on both edges (degree 2 → degree 3) form a left eigenvector of B(H23) with
eigenvalue r (this uses r² = 2z + 1), so ρ(H23) = r = ρ₀. ∎

**Equality (not in the Lean file).** Suppose ρ(G) = ρ₀. If F(z,x') < 0 for some x', then F(z',x') < 0 for
some z' < z, and Step 2 at z' would give ρ(G) ≥ 1/z' > ρ₀. So F(z,·) ≥ 0. As c ≠ 1, the test vector then
forces m = 0 and F(z,x) = 0, so Q(z)x = 0. At a degree 3 vertex with a directed edges to degree 3 this reads
1 + 2z² = z(a + (3 − a)c), which holds for a = 1 and, as c ≠ 1, only for a = 1. Now the edges between degree 2
and degree 3 form a bipartite 2-regular multigraph, a union of even cycles; colour them alternately. Mapping
the two colours to the two edges of H23 and the remaining edges (or half-loops) to its half-loop makes G a
lift of H23. Conversely a lift has the same universal cover, hence the same ρ.

## Checks

`check.py` samples random connected multigraphs (up to 7 + 7 vertices, with loops, half-loops and multiple
edges). On 12754 graphs it confirms ρ(G) ≥ ρ₀, the exact formula for F(z,x), and the equality case (1050
graphs). It is a sanity check, not part of the proof.

## Scope and uncertainty

- The Lean file defines ρ as the spectral radius of B; its identity with the growth rate of the universal
  cover is Corollary 2.5 of the paper and is not formalized.
- Conjecture 1 of the paper (girth bound n(D(H23),g) ≥ ρ(H23)^((1+o(1))g/2)) does not follow directly,
  since the constants in the ball-growth estimate depend on G. It is not claimed.
- Prior art: no solution found in web searches (extracts only), nor in the reachable trackers. The same
  authors with S. Ben-Shimon, arXiv:2607.17895 (July 2026), open question 1 of the final section, still ask for minimum
  results for B; their theorems concern the adjacency matrix. GitHub issue search was rate limited; Zenodo,
  the Palomar registry and the Semantic Scholar citation list could not be opened.
- Routes B and C of this project worked on the same statement at the same time; route C also has an accepted
  Lean file.

## References

1. S. Hoory, On the Girth of Graph Lifts, arXiv:2401.01238.
2. I. Eisner, S. Hoory, Entropy and the growth rate of universal covering trees, arXiv:2410.10337.
3. S. Ben-Shimon, I. Eisner, S. Hoory, A New Lower Bound on the Spectral Radius of Graphs with Prescribed
   Average Degree, arXiv:2607.17895.
4. O. Angel, J. Friedman, S. Hoory, The non-backtracking spectrum of the universal cover of a graph,
   Trans. AMS 367 (2015) (the matrix I − uA + u²(D − I) is the one in the Ihara–Bass formula; Step 1 is
   proved directly here).
