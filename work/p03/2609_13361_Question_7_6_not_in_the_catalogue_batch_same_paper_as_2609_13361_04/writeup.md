# Question 7.6 of arXiv:2609.13361: the answer is no

**Source.** A. Dochtermann, E. Huang, K. Mawhinney, S. Oh, Y. Xu, *Matroids with cycle systems are regular*, arXiv:2609.13361v1, Question 7.6.

**Verdict.** Negative answer, by an explicit counterexample, checked in Lean (`solution.lean`, checker id `own_arXiv_2609_13361_Question_7_6_28f00c7f`). The matroid and circuit system are the paper's own Example 6.8, used there for another purpose. In addition, 5 is the smallest corank in which this can happen (Section 3; not formalized in Lean).

## 1. Statement

M is a matroid on a finite set E, of corank g = |E| - r(M). A cycle is a union of circuits. For sets C_1, ..., C_g and S ⊆ [g], the unique union C_S is the set of elements lying in exactly one C_i with i ∈ S. A cycle system is a set of g cycles such that C_S is dependent for every nonempty S. A circuit system is a cycle system whose members are circuits.

> **Question 7.6.** Suppose M is a connected matroid with circuit system C. Is the unique union operator P([g]) → P(E), S ↦ C_S, injective?

## 2. Counterexample

Let M = U_{1,6} on {1,...,6}. Its circuits are exactly the 2-element subsets, so M is connected, and its corank is 5. Let

C_1 = {1,2}, C_2 = {1,3}, C_3 = {1,4}, C_4 = {2,5}, C_5 = {2,6}.

View these as the edges of a tree T on the vertices 1,...,6. For S ⊆ [5], C_S is the set of vertices of degree 1 in the subgraph with edge set S.

*C is a circuit system.* For S nonempty the subgraph is a forest with at least one edge, so it has at least two vertices of degree 1. So |C_S| ≥ 2 > r(M), and C_S is dependent.

*The operator is not injective.* With all five edges, vertices 1 and 2 have degree 3 and vertices 3, 4, 5, 6 have degree 1. Removing the edge C_1 = {1,2} lowers the degrees of 1 and 2 to 2 and changes nothing else. Hence

C_{{1,2,3,4,5}} = {3,4,5,6} = C_{{2,3,4,5}}. ∎

**Every corank g ≥ 5.** In U_{1,g+1} take the edges of any tree on g+1 vertices that has two adjacent vertices u, v of degree at least 3; such trees exist for all g ≥ 5. Let S consist of the edge uv, two further edges at u and two further edges at v. As before the edges form a circuit system, and C_S = C_{S \ {uv}} is the set of the four other end vertices.

**Relation to Conjecture 7.4.** The common value {3,4,5,6} is not a circuit, so this does not contradict Conjecture 7.4 (uniqueness when C_S is a circuit).

## 3. Corank 5 is smallest possible

**Proposition.** If M has a circuit system C = {C_1,...,C_g} with g ≤ 4, then S ↦ C_S is injective.

Facts used: M is binary (Theorem 4.3 of the paper); if e ∈ C_{[g]} ∩ C_i then C \ {C_i} is a cycle system of M \ e (Proposition 2.19(1)). Also, the members of a cycle system are linearly independent over F_2, since the symmetric difference over a nonempty S contains C_S ≠ ∅. So in a binary matroid they form a basis of the circuit space, whose dimension is the corank. The C_i are pairwise distinct for the same reason.

*Proof.* Suppose C_S = C_T with S ≠ T. Let I = S ∩ T and P = S Δ T, which is nonempty.

(a) *Each x ∈ C_P lies in at least two C_i with i ∈ I.* Let k be the number of i ∈ I with x ∈ C_i. The element x lies in exactly one member indexed by P, say with index in S \ T (the other case is symmetric). Then x ∈ C_S iff k = 0, and x ∈ C_T iff k = 1. These are equivalent, so k ≥ 2.

(b) *|I| ≥ 3.* C_P is dependent, so it contains a circuit D. By (a), |I| ≥ 2. If I = {i,j}, then D ⊆ C_i ∩ C_j, so C_i = D = C_j, contradicting distinctness.

(c) As g ≤ 4, now g = 4, I = {1,2,3} after renumbering, and P is a single index; write Z for that circuit, so C_P = Z. By (a) each element of Z lies in at least two of C_1, C_2, C_3. Let W be the total unique union of C_1, C_2, C_3, Z. It is dependent, so nonempty. It misses Z, because elements of Z lie in at least three members. So W contains an element e of some C_i, i ≤ 3; renumber so that e ∈ C_1. Then {C_2, C_3, Z} is a cycle system of M \ e, hence a basis of the circuit space of the binary matroid M \ e.

Let V be the unique union of C_2, C_3, Z. Each element of Z lies in C_2 or C_3, so V ∩ Z = ∅ and V ⊆ C_2 Δ C_3. V is dependent in M \ e, so it contains a circuit K of M \ e, and K is the symmetric difference of a nonempty subfamily of {C_2, C_3, Z}. Since Z ⊄ C_1, there is z ∈ Z \ C_1, and z ∈ C_2 ∩ C_3 by (a). All seven cases fail:

- K = C_2 or K = C_3: then z ∈ K ∩ Z = ∅.
- K = C_2 Δ C_3: K ∩ Z = ∅ forces every element of Z, being in C_2 or C_3, to lie in both. So Z ⊆ C_2 and Z = C_2, a contradiction.
- K = Z: impossible, since K ∩ Z = ∅ and K ≠ ∅.
- K = Z Δ C_2 or Z Δ C_3: K misses Z only if Z ⊆ C_2 (respectively C_3), so Z equals that circuit, a contradiction.
- K = C_2 Δ C_3 Δ Z: z lies in all three sets, so z ∈ K ∩ Z, a contradiction. ∎

## 4. Verification

- `solution.lean` states Question 7.6 as a universally quantified assertion and proves its negation with the example above (axioms: propext, Classical.choice, Quot.sound). Connectedness is stated as "any two distinct elements lie in a common circuit".
- `verify.py` rechecks the example from the definitions and finds collisions in one tree of each corank 5 to 10. It also enumerates all circuit systems of corank g ≤ 4 in binary matroids up to repeated incidence vectors (1, 1, 14 and 528 connected labelled ones for g = 1, 2, 3, 4) and finds no collision, in agreement with Section 3.
- A collision was first found by computer in a 7-element binary matroid of rank 2 and corank 5; U_{1,6} is a smaller example.

## 5. Prior art, and what is uncertain

No earlier answer to Question 7.6 was found. Searched: the web, GitHub code search, and the repositories that treat this paper. `kolinhuang0427/open-math-results` claims Conjectures 7.4 and 7.5 and does not mention Question 7.6. `cmu-l3/reuF2F` only states Conjecture 7.5. Not searched or incomplete: Zenodo, the Palomar registry and Semantic Scholar (not reachable), one tracker entry (`omr/results`, not accessible), and GitHub issue search by keyword (rate limited; the search by arXiv number returned nothing). Novelty is therefore likely but not certain. The mathematics of Section 2 is certain. Section 3 relies on the quoted results of the paper.

## References

1. A. Dochtermann, E. Huang, K. Mawhinney, S. Oh, Y. Xu, *Matroids with cycle systems are regular*, arXiv:2609.13361.
2. S. Corry, A. Dochtermann, et al., *Cycle systems, coparking functions, and h-vectors of matroids*, arXiv:2509.11460.
