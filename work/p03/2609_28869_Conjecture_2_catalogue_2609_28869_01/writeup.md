# Conjecture 2 of arXiv:2609.28869 (Horozov): boundary cohomology pairing for GL_m(Z)

**Verdict: ill-posed as printed (degree misprint).** With the printed N the statement is false for every m.
With the correct N (one less) it is true, by standard Poincaré duality. The paper itself states
the corrected version later on, as Theorems 72 and 73. No new theorem is claimed here.

## Source and exact statement

*Computations of Cohomology of Arithmetic Groups, Part 1*, arXiv:2609.28869v1, Conjecture 2:

> For every highest weight representation V of GL_m there is a nondegenerate pairing for the boundary cohomology
> H^p_∂(GL_m(Z),V) ⊗ H^{N-p}_∂(GL_m(Z),V⊗det^{m-1}) → H^N_∂(GL_m(Z),det^{m-1}) = C,
> where N = m(m+1)/2 − 1 is the dimension of the boundary component.

Notation (paper, Introduction): Γ = GL_m(Z), S = Γ\GL_m(R)/(O(m)·R_{>0}), S̄ is its Borel–Serre compactification, and
H^q_∂(Γ,V) = H^q(∂S̄, Ṽ), where V is a complex irreducible rational representation.

The same paper, Section 7:

* **Theorem 72**: H^q_∂(GL_n(Z),V*) ≅ H^q_∂(GL_n(Z),V), non-canonically.
* **Theorem 73**: *if N is the dimension of the boundary of the Borel–Serre compactification*, there is a perfect pairing
  H^q_∂(V) ⊗ H^{N−q}_∂(V*⊗det^{n−1}) → H^N_∂(det^{n−1}).

I found no proof printed after either theorem in the text of v1. Together they are Conjecture 2 with "N" meaning the actual dimension.

## The printed value of N is wrong

dim S = m² − m(m−1)/2 − 1 = m(m+1)/2 − 1. This is the dimension of S, not of its boundary.
For m ≥ 2 the boundary has dimension **d = m(m+1)/2 − 2**. (For m = 1 the boundary is empty.)

**Claim.** With N = m(m+1)/2 − 1 the conjecture fails for every m ≥ 1.

*Proof.* For m = 1, ∂S̄ is empty, so H^0_∂ = 0 ≠ C. For m ≥ 2, H^•_∂(Γ,V) = H^•(M,V)^Q, where M is a closed d-manifold
and Q a finite group (see below), so H^N_∂ = H^{d+1}_∂ = 0 ≠ C. The nondegeneracy also fails, not only the "= C":
H^0_∂(Γ,C) ≠ 0 while its partner H^N_∂(Γ,det^{m−1}) is 0. ∎

The paper's own tables show this:

* m = 4: family (A8') gives H^q_∂(GL_4(Z),det) = C for q = 3 and q = 8, and 0 otherwise. The top degree is 8, but the formula gives N = 9.
  Family (A8) gives H^q_∂(GL_4(Z),C) = C exactly for q = 0, 5. The matching is 0+8 and 5+3, i.e. N = 8.
* m = 3: Section 4.4 says "H^0_∂ and H^4_∂ are dual", so N = 4, but the formula gives 5.

## The corrected statement, with proof

**Proposition.** Let m ≥ 2 and d = m(m+1)/2 − 2. For every irreducible rational V and every p there are perfect pairings

(a) H^p_∂(Γ,V) × H^{d−p}_∂(Γ,V*⊗det^{m−1}) → H^d_∂(Γ,det^{m−1}) = C (canonical up to orientation);

(b) H^p_∂(Γ,V) × H^{d−p}_∂(Γ,V⊗det^{m−1}) → C (canonical up to a scalar).

*Proof.*

**Setup.** Let X be the space of positive definite symmetric real m×m matrices of determinant 1, with γ·S = γSγ^T. Then
X = GL_m(R)/(O(m)R_{>0}) as a Γ-space. Let X̄ be the Borel–Serre bordification: a contractible manifold with corners with interior X,
on which Γ acts properly with compact quotient. As a topological manifold with boundary, its boundary ∂X̄ has dimension d.
Choose a torsion-free normal subgroup Γ' of finite index and put Q = Γ/Γ'. Γ' acts freely, so M = Γ'\∂X̄ is a closed topological d-manifold.
Since Γ acts on ∂X̄ with finite stabilisers and the coefficients have characteristic 0,
H^p_∂(Γ,V) = H^p(M,V)^Q, where V also denotes the local system on M. (−1 acts trivially on X; it contributes only the condition of
invariance, as it does in the stalks of Ṽ.)

**Orientation character.** X̄ is contractible, hence orientable. An orientation of X̄ orients ∂X̄ by the outward normal, and
homeomorphisms of X̄ preserve "outward". So γ changes the orientation of ∂X̄ by the same sign as that of X.
On the open cone of all positive definite matrices, which is X × R_{>0}, γ acts by the restriction of the linear map S ↦ γSγ^T of Sym²(R^m),
whose determinant is det(γ)^{m+1}. It acts trivially on the factor R_{>0}, because det γ = ±1. So the sign on X is
det(γ)^{m+1} = det(γ)^{m−1}. Hence the complexified orientation local system of M is C⊗det^{m−1}, Q-equivariantly.

**(a).** Poincaré duality with local coefficients on the closed manifold M gives a perfect pairing of finite-dimensional spaces

H^p(M,V) × H^{d−p}(M,V*⊗det^{m−1}) → H^d(M,det^{m−1}) → C,

where the last map is the sum of the fundamental-class evaluations over the components. It is Q-invariant by the previous paragraph.
A Q-invariant perfect pairing of finite-dimensional complex Q-representations is perfect on Q-invariants (Maschke: the invariants pair to zero
with the nontrivial isotypic part). This is (a). For V trivial and p = 0 it gives H^d_∂(Γ,det^{m−1}) ≅ H^0_∂(Γ,C)*, which is C because ∂S̄ is connected:
for m ≥ 3, ∂X̄ is homotopy equivalent to the Tits building of SL_m(Q), which is connected; for m = 2, the components of ∂X̄ correspond to
the points of P¹(Q), which Γ permutes transitively.

**(b).** The Q-automorphism θ(g) = g^{−T} of GL_m preserves Γ, and S ↦ S^{−1} is a θ-equivariant homeomorphism of X.
The Borel–Serre construction is functorial for Q-automorphisms, so this map extends to a θ-equivariant homeomorphism of X̄ and hence of ∂X̄. Therefore
H^p_∂(Γ,W) ≅ H^p_∂(Γ,W∘θ) for every W. If V has highest weight λ, then V∘θ is irreducible with highest weight −w₀λ, so V∘θ ≅ V*.
Also det^{−1} = det on Γ. Taking W = V*⊗det^{m−1} gives H^{d−p}_∂(Γ,V*⊗det^{m−1}) ≅ H^{d−p}_∂(Γ,V⊗det^{m−1}).
Substituting this in (a) gives (b). ∎

## Checks

`check.py` (exact arithmetic, all assertions pass):

* det(S ↦ gSg^T on Sym²) = det(g)^{m+1} on 20 random g ∈ GL_m(Z) for each m = 1..5.
* m = 2: the boundary is B(Z)\R, so H^p_∂(V) = H^p(B(Z),V) with B(Z) = Z ⋊ {±1}². For V = Sym^n⊗det^k with n ≤ 8, k = 0, 1:
  h^0(V) = h^1(V⊗det) and h^1(V) = h^0(V⊗det), so the degrees add up to 1 = d, not to 2 = N.

## Prior art and what remains uncertain

* The corrected statement is standard. For SL_3(Z), where d = 4, the pairing H^•(∂S,M_λ) × H^{4−•}(∂S,M_{λ*}) → Q is in Section 6.2 of
  Bajpai–Harder–Horozov–Moya Giusti (arXiv:1812.03734), with a reference there to earlier work. Their exponent 4 confirms the correction.
* That N is a misprint is an inference. It rests on the words "the dimension of the boundary component", Theorem 73, and the paper's tables.
* The proof cites, and does not reprove, the Borel–Serre theorem, functoriality of the bordification, and Poincaré duality.
* The GitHub part of the prior-art lookup was rate-limited on every attempt; Zenodo, Semantic Scholar and the Palomar registry were not reachable.
* No Lean file: Mathlib has neither the Borel–Serre compactification nor boundary cohomology of arithmetic groups, and a substitute
  definition would not state the paper's conjecture.
* Conjectures 3 and 8 of the paper use the same N and presumably need the same correction. They were not studied.

## References

* arXiv:2609.28869v1: Introduction, Conjecture 2, families (A8) and (A8'), Section 4.4, Theorems 72 and 73.
* J. Bajpai, G. Harder, I. Horozov, M. Moya Giusti, *Boundary and Eisenstein cohomology of SL_3(Z)*, Math. Ann. 377 (2020), arXiv:1812.03734, Section 6.2.
* A. Borel, J.-P. Serre, *Corners and arithmetic groups*, Comment. Math. Helv. 48 (1973), 436–491 (cited from general knowledge, not opened).
