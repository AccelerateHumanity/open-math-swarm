# Units of the representation ring of S_n (arXiv:2407.18152, Conjecture 17)

**Source.** J. Sun, C. Zhang, H. Zhu, *Kronecker coefficients and Harrison centers of the representation ring of the symmetric group: a computational approach*, arXiv:2407.18152v4, Section 6, Conjecture 17.

**Printed statement.** "For any n ∈ N, the unit group U(R(S_n)) of the representation ring of real numbers R(S_n) is isomorphic to the Klein four-group."

**Conventions.** Definition 1 of the paper takes R(G) to be the ring with Z-basis the classes of the irreducible complex representations, with ⊕ and ⊗. The paper proves the case n = 6 (Theorem 9) and says that small n are similar.

**Correction.** For n ≤ 1 the group S_n is trivial, R = Z and U = {1, -1}, so the printed statement is false there. It has to be read for n ≥ 2.

## Verdict

True for all n ≥ 2: U(R(S_n)) = {1, -1, [sgn], -[sgn]}. **We do not claim this as a new result.** It is an immediate consequence of a theorem of K. Yamauchi (1991) on the units of finite order in a character ring. A complete elementary proof is below and is formalized in `solution.lean`.

## Prior art

R. Carman, *Unit groups of representation rings and their ghost rings as inflation functors*, arXiv:1611.00848 (last section, reference [12]) says that Yamauchi proved that the units of finite order of R_K(G), K of characteristic 0 and large enough, are exactly ±χ, with χ a linear character of G. The reference given is K. Yamauchi, *On the units in a character ring*, Hokkaido Math. J. 20 (1991), 477-479. We read the quotation in arXiv:1611.00848, not Yamauchi's paper, which we could not open.

The conjecture follows at once. Characters of S_n are integer valued, so by step 1 below U(R(S_n)) embeds in {1,-1}^classes and all units have finite order. The linear characters of S_n (n ≥ 2) are 1 and sgn.

We found no text that states the corollary for S_n or mentions Conjecture 17 as settled.

## Proof

Identify an element x of R(S_n) with its (virtual) character; this is injective since irreducible characters are linearly independent. Let <a,b> = (1/n!) Σ_g a(g) b(g^-1).

0. **Characters of S_n are integer valued.** If k is prime to the order N of g, then g^k has the same cycle type as g, so g and g^k are conjugate. Let ρ be a representation with character χ. As ρ(g)^N = 1, ρ(g) is diagonalizable with eigenvalues ζ^a, ζ a primitive N-th root of unity, so χ(g) = Σ_a d_a ζ^a with d_a ∈ N. The automorphism ζ ↦ ζ^k of Q(ζ) sends χ(g) to Σ_a d_a ζ^{ka} = χ(g^k) = χ(g). Hence χ(g) is rational; it is an algebraic integer, so it is an integer.
1. **A unit has values ±1.** If uv = 1 in R(S_n), then u(g)v(g) = 1 in Z for each g, so u(g) = ±1.
2. **A unit is ± an irreducible character.** Write u = Σ m_i χ_i with m_i ∈ Z. As g^-1 is conjugate to g, <u,u> = (1/n!) Σ u(g)^2 = 1, and by orthogonality <u,u> = Σ m_i^2. So exactly one m_i is nonzero, and it is ±1.
3. **It has degree one.** With u = ±χ, χ(1) is a positive integer equal to ±1, so χ(1) = 1 and χ is a homomorphism S_n → {1,-1}. Such a homomorphism is trivial or the sign.
4. **Conclusion.** So U(R(S_n)) ⊆ {±1, ±sgn}. All four are units, since each has square 1. For n ≥ 2 a transposition has sign -1, so the four are distinct: at (identity, transposition) their values are (1,1), (-1,-1), (1,-1), (-1,1). A group of order four in which every square is 1 is the Klein four-group. ∎

**Real coefficients.** The words "of real numbers" could mean real representations. The answer is the same: complexification embeds the real representation ring in R(S_n) as a subring, and it contains ±1 and ±sgn. This remark is not part of the Lean file.

## Checks

* `solution.lean`: accepted by the checker, id `own_arXiv_2407_18152_Conjecture_17_96919751`, axioms propext, Classical.choice, Quot.sound only. `Statement` is: for all n ≥ 2, the unit group of the representation ring of `Equiv.Perm (Fin n)` satisfies Mathlib's `IsKleinFour`. The ring is defined as the free abelian group on isomorphism classes of finite-dimensional complex representations modulo [V ⊕ W] = [V] + [W], with product ⊗. The file proves that the irreducible classes form a Z-basis (`irrBasis`), which is the definition in the paper, and that there are exactly two units for n ≤ 1 (`card_units_of_le_one`). The construction of the ring is taken from our Conjecture 18 file.
* `check.py`: for n = 0,...,6 it lists all sign vectors that are integral combinations of irreducible characters. It finds 2, 2, 4, 4, 4, 4, 4.

## What remains uncertain

Only the history: Yamauchi's paper was seen through a quotation. GitHub issue search (rate limit), Zenodo, the Palomar registry and Semantic Scholar could not be searched.

## References

1. J. Sun, C. Zhang, H. Zhu, arXiv:2407.18152v4.
2. K. Yamauchi, On the units in a character ring, Hokkaido Math. J. 20 (1991), 477-479 (not opened).
3. R. Carman, arXiv:1611.00848 (quotes 2; the relevant passages read).
