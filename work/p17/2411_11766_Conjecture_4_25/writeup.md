# Conjecture 4.25 of arXiv:2411.11766 is false in both directions

**Source.** M. Aiguier, R. Pascual, *How Far Does Łoś's Theorem Extend To Kripke–Joyal Semantics? Sufficient Conditions, Counterexamples, and a Conjecture*, arXiv:2411.11766v2, Section 4.4.

**Statement (quoted).** "Conjecture 4.25. Łoś's property for full FOL holds in locally presentable topos C if, and only if C admits a conservative family of logical points commuting with filtered colimits."

The paper adds: "The sufficient direction is a direct consequence of the equivalence (3). The necessary direction remains to be investigated."

**Definitions.**
- *Łoś's property* (Def. 4.22): for every signature, every family (M_i)_{i in I} of inhabited structures, every ultrafilter F on I, every formula-in-context x.φ and every global element α: 1 → (∏_I M_i)_x, the filtered product ∏_F M satisfies φ at μ_I∘α iff {i : M_i satisfies φ at p_i∘α} ∈ F. "Inhabited" is Def. 4.1: M_s → 1 is an epimorphism for every sort s.
- ∏_F M is the colimit over J ∈ F of ∏_{j∈J} M_j. A relation symbol is interpreted by the filtered colimit of its interpretations.
- A *logical point* is a geometric morphism whose inverse image p\* : C → Set also preserves the subobject classifier and exponentials.

**Verdict.** Disproved.
- **A ("only if", the direction the paper leaves open).** The topos Set^{0→1} has Łoś's property but no conservative family of logical points.
- **B ("if", the direction the paper calls a direct consequence).** The topos Set^ℕ has a conservative family of logical points, and these preserve all limits and colimits, but it does not have Łoś's property.

`solution.lean` proves both, and our checker accepted it (id `own_arXiv_2411_11766_Conjecture_4_25_a8697da8`; axioms: propext, Classical.choice, Quot.sound). `solution : ¬ Statement` is derived from A. `only_if_direction_fails`, `if_direction_fails` and `both_directions_fail` are in the same file.

## A. Set^{0→1} refutes "only if"

Let D be a category with finitely many objects and finitely many arrows, and C = Set^D.

### A1. C has Łoś's property

Limits and colimits in C are pointwise. If all M_i are inhabited, every set (M_i)_s(d) is nonempty. Hence (∏_F M)_s(d) is the usual ultraproduct of the nonempty sets (M_i)_s(d), and every element of it is the class of some element of ∏_I (M_i)_s(d).

*Claim.* For every formula φ in context Γ, every d ∈ D and every x = (x_i) ∈ ∏_I (M_i)_Γ(d),

  [x] ∈ ⟦φ⟧_{∏_F M}(d)  iff  {i : x_i ∈ ⟦φ⟧_{M_i}(d)} ∈ F.

The proof is by induction on φ, using the usual description of subobjects of functors.
- *Equations.* Terms commute with μ_I and with the projections, and two classes are equal iff representatives agree on a set in F.
- *Relations.* The interpretation in ∏_F M at d is the set of classes of tuples that lie in the relation for all i in some J ∈ F.
- *⊥, ⊤, ∧, ∨.* These are computed pointwise in d, and F is an ultrafilter.
- *⇒ and ¬.* x ∈ ⟦φ⇒ψ⟧(d) iff for every arrow f: d→e, x·f ∈ ⟦φ⟧(e) implies x·f ∈ ⟦ψ⟧(e). There are finitely many f, and F commutes with finite conjunctions and with implication.
- *∃.* This is pointwise. Choose witnesses for the i where they exist, and arbitrary elements elsewhere (the sorts are nonempty).
- *∀.* x ∈ ⟦∀y φ⟧(d) iff for every f: d→e and every y ∈ M_s(e), (y, x·f) ∈ ⟦φ⟧(e). There are finitely many f. For a fixed f, "for all y ∈ (∏_F M)_s(e)" transfers as in the classical proof, by choosing a counterexample y_i whenever there is one.

A global element α satisfies φ iff its value at each of the finitely many d lies in ⟦φ⟧(d). Intersecting finitely many sets of F gives Łoś's property. ∎

### A2. Set^{0→1} has no conservative family of logical points

Let U be the subterminal object with U(0) = ∅ and U(1) = 1.
- 0^U = 0. An element of 0^U(d) is a map Hom(d,–) × U → 0, and the left side is nonempty at 1.
- Let p\* be the inverse image of a logical point. It preserves the initial object (it has a right adjoint) and exponentials, so ∅^{p\*U} ≅ p\*(0^U) ≅ p\*(0) = ∅. Hence p\*U ≠ ∅.
- p\*U → p\*1 = 1 is injective, so it is a bijection.
- Thus every logical point inverts U → 1, which is not an isomorphism. No family of logical points is conservative. ∎

By A1, Set^{0→1} has Łoś's property, so "only if" fails.

*Remark.* The obstruction is general. A conservative family of logical points forces C to be Boolean, because p\* preserves A ∨ ¬A and Sub is Boolean in Set. By A1, Łoś's property does not force this.

## B. Set^ℕ refutes "if"

The coordinate projections p_n\* : Set^ℕ → Set preserve all limits and colimits. They have right adjoints, and they preserve exponentials and Ω, both of which are computed coordinatewise. They are jointly conservative. So the right-hand side of the conjecture holds, in every reading of "compatible with ultraproducts".

Take one sort and one propositional constant P. Let M_i (i ∈ ℕ) have the terminal object as its sort, with P true exactly at the coordinates n ≠ i. Let F be a nonprincipal ultrafilter on ℕ.
- No M_i satisfies P, so the index set is ∅ ∉ F.
- At coordinate n, P holds in ∏_{j∈J} M_j iff n ∉ J. Since ℕ∖{n} ∈ F, P holds in ∏_F M at n. This is true for every n, so ∏_F M satisfies P.

Łoś's property fails. ∎

The transfer argument in the paper gives, for each point separately, a set in F. Infinitely many such sets need not have an intersection in F.

## Two easy complements (by hand, not in the Lean file)

1. *A correct sufficient condition.* If C has a **finite** conservative family of logical points whose inverse images preserve small products and filtered colimits, then C has Łoś's property. Each p_k\* carries the family M_i to inhabited structures and carries filtered products to filtered products. By conservativity, α factors through ⟦φ⟧ iff this holds after every p_k\*. Now apply Łoś in Set finitely often. This covers Set × Set and G-Set.
2. *A necessary condition.* If C has Łoś's property, there is no infinite family (U_n)_{n∈ℕ} of pairwise disjoint nonzero subobjects of 1. Suppose there is one. Let P be interpreted in M_n by ¬U_n, and let W = ⋁_{J∈F} ⋀_{j∈J} ¬U_j be its interpretation in the ultraproduct, F nonprincipal. For each n, the set ℕ∖{n} shows W ≥ U_n, and W ≥ ¬⋁U_n. So ¬W = 0, and the ultraproduct satisfies ¬¬P. But M_n satisfies ¬¬P iff ¬U_n = 1 iff U_n = 0, which never happens.

## How the Lean statement encodes the paper

- C is a category with objects in `Type 1` and morphisms in `Type`, locally presentable, with limits (automatic for locally presentable categories), cartesian closed, with a subobject classifier.
- Formulas are interpreted as subobjects, as in Section 3.1. Satisfaction is factorization through ⟦φ⟧ (Def. 3.3).
- Joins, implication, ∃ and ∀ are defined by their universal properties: least or greatest subobject with the property defining the Heyting operation or the adjoint. A dummy value would be used only if no such subobject existed, which never happens in a topos.
- A filtered product is any structure that is sortwise the colimit, compatible with function symbols, with relations interpreted by the union of the images. In a Grothendieck topos this union is the filtered colimit of the relations, since filtered colimits preserve monomorphisms. `exists_filteredProduct` proves that filtered products exist in every Set^D with D small, so A1 is not vacuous.
- "Commuting with filtered colimits" is kept as a separate condition, although it follows from having a right adjoint.

## Uncertainties and scope

- Both counterexamples also work if "inhabited" is read as "has a global element". In A this only restricts the structures considered, and in B the sorts are terminal.
- The authors may have intended a finite family, or a Boolean topos. Such corrected versions are not settled here. In particular I do not know whether a Boolean locally presentable topos with Łoś's property must have a conservative family of logical points.
- Prior art: our tracker lookup, a GitHub search by arXiv number and web searches found no earlier proof or refutation. Some GitHub content searches were refused (rate limit). Zenodo, the Palomar registry and Semantic Scholar could not be opened.

## References

- M. Aiguier, R. Pascual, arXiv:2411.11766v2.
- S. Mac Lane, I. Moerdijk, *Sheaves in Geometry and Logic*, Section VI.6 (Kripke–Joyal semantics), cited through the paper above.
