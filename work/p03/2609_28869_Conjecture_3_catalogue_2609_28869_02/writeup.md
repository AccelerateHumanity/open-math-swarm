# arXiv:2609.28869v1, Conjecture 3 (Horozov) — verdict: ill_posed (degree misprint)

## Source and statement
Section 1 of arXiv:2609.28869v1 (*Computations of Cohomology of Arithmetic Groups, Part 1*) states:

> Conjecture 3. H^p_∂(GL_m(Z),V) = H^p_Eis(GL_m(Z),V) + H^{N-p}_Eis(GL_m(Z), V ⊗ det^{m-1}),

with N taken from Conjecture 2, where N = m(m+1)/2 − 1 is "the dimension of the boundary component".
H_∂ is the cohomology of the Borel–Serre boundary, H_Eis is the image of the restriction map
r : H^•(Γ,V) → H^•_∂(Γ,V), and V is a complex irreducible highest-weight representation. The two
summands on the right lie in different spaces, so "=" can only mean an abstract isomorphism. The
weakest reading is equality of dimensions, and the counterexample below already breaks that.

## The printed statement fails for every m ≥ 2
X = GL_m(R)/O(m)R_{>0} has dimension n = m(m+1)/2 − 1 = N. Its Borel–Serre boundary has dimension
d = N − 1 = m(m+1)/2 − 2. The paper's own Theorems 72–74 use the dimension of the boundary, and the
paper's tables match d (see the Conjecture 2 record: H^q_∂(GL_4(Z),det) ≠ 0 exactly for q = 3, 8 = d).

**Explicit case m = 2, V = det, p = 1.** Here N = 2, Γ = GL_2(Z), and there is one cusp, so
H^•_∂(Γ,V) = H^•(B(Z),V) with B(Z) = T(Z) ⋉ N(Z), T(Z) = {diag(ε1,ε2)} and N(Z) ≅ Z.
The torus element t acts on N(Z) by x ↦ ε1ε2 x, so H^1(N(Z),C) ≅ det as a T(Z)-module. Therefore
H^1_∂(det) = (H^1(N)⊗det)^{T(Z)} = C. The right-hand side is
H^1_Eis(det) + H^1_Eis(det⊗det = C), and it is 0, because
H^1(GL_2(Z),W) ⊂ H^1(SL_2(Z),C)^{±} = 0 for W = C or det. (SL_2(Z) has finite abelianization
Z/12, and det is trivial on SL_2(Z).) So the left side has dimension 1 and the right side has
dimension 0.

**General m ≥ 2, V = det^{m-1}, p = N − 1 = d.** Let c = dim H^0_∂(Γ,C) ≥ 1; the boundary is
nonempty. By the corrected theorem below, dim H^d_∂(det^{m-1}) = c and
dim H^d_Eis(det^{m-1}) = c − dim H^0_Eis(C) = c − 1. The printed right-hand side is
H^d_Eis(det^{m-1}) + H^1_Eis(C), which has dimension at most c − 1 + dim H^1(GL_m(Z),C) = c − 1,
since GL_m(Z) has finite abelianization. So the left side has dimension c and the right side at
most c − 1.

For m = 1 the boundary is empty and both sides are 0.

So the printed statement is false for every m ≥ 2. This is because of a misprint: N should be
replaced by d = m(m+1)/2 − 2. The author clearly did not intend this, since the paper's
Theorem 74 and its computations use d.

## Corrected statement (true, standard; the paper's Theorem 74)
For every m ≥ 1, every p and every finite-dimensional complex rational representation V of GL_m:

dim H^p_∂(Γ,V) = dim H^p_Eis(Γ,V) + dim H^{d-p}_Eis(Γ, V ⊗ det^{m-1}),  d = m(m+1)/2 − 2.

More precisely, there is an exact sequence 0 → H^p_Eis(V) → H^p_∂(V) → H^{d-p}_Eis(V*⊗det^{m-1})^* → 0.

**Proof.**
1. Let Γ' = Γ(3), let G = Γ/Γ', and let M = Γ'\X̄ be the Borel–Serre compactification. M is a
   compact manifold with boundary of dimension n, and ∂M has dimension d. An element g ∈ GL_m(R)
   acts on positive definite matrices by S ↦ gSg^T and preserves the scalar ray, so the
   orientation sign on X is sign(det g)^{m+1}. Elements of Γ' have det ≡ 1 mod 3, so det = 1 and Γ'
   preserves orientation. G acts on M and on ∂M, and both orientations change by the same
   character ε = det^{m+1} = det^{m-1}, because the outward normal is preserved.
2. Take the long exact sequence of the pair (M,∂M) with coefficients in Ṽ, together with
   Poincaré–Lefschetz duality H^{p+1}(M,∂M;Ṽ) ≅ H^{n-p-1}(M;Ṽ*)^* and Poincaré duality on the
   closed manifold ∂M. Under these identifications the connecting map
   δ : H^p(∂M,Ṽ) → H^{p+1}(M,∂M;Ṽ) is, up to sign, the transpose of the restriction
   r : H^{d-p}(M,Ṽ*) → H^{d-p}(∂M,Ṽ*). Hence Im r_V^p = ker δ = Ann(Im r_{V*}^{d-p}).
   All of these maps are G-equivariant once the dual side is twisted by ε.
3. G is finite and the coefficients have characteristic 0, so taking G-invariants is exact. It
   gives H^•(Γ,V) = H^•(Γ',V)^G, the same for the boundary, and Eis_Γ = (Eis_{Γ'})^G. The
   G-invariant perfect pairing H^p_∂(Γ',V) × H^{d-p}_∂(Γ',V*⊗ε) → C restricts to a perfect
   pairing between the G-invariant parts, and it kills the pairing of invariants with
   non-trivial isotypic parts. Hence Ann_{W^G}(U^G) = Ann_W(U) ∩ W^G for a G-stable subspace U.
   So Eis^p_Γ(V) = Ann(Eis^{d-p}_Γ(V*⊗det^{m-1})), and this gives the exact sequence.
4. θ(g) = (g^T)^{-1} is a Q-automorphism of GL_m that preserves Γ. The map S ↦ S^{-1} is a
   θ-equivariant isometry of X, so θ acts compatibly on X̄, on ∂X̄ and on the restriction map.
   (This uses the functoriality of the Borel–Serre construction; I did not re-derive it in
   detail.) Since V∘θ ≅ V* and det∘θ = det^{-1}, which equals det on Γ, we get
   dim Eis^q(V*⊗det^{m-1}) = dim Eis^q(V⊗det^{m-1}). ∎

I make no claim about Hecke-equivariance; the printed conjecture does not mention it. The
corrected statement is classical: it is Harder's maximal-isotropy of Eisenstein cohomology
(Harder's notes; Bajpai–Harder–Horozov–Moya Giusti, arXiv:1812.03734, for GL_3; Harder–Raghuram,
arXiv:1405.6513, Prop. 6.7, for GL_N). It is also stated without proof as Theorem 74 of the
source paper.

## Uncertainty
- I did not open the cited references; I saw only search extracts. The proof above follows the
  standard argument.
- Prior-art search: GitHub found nothing (partly rate-limited). Zenodo, Palomar and Semantic
  Scholar were blocked.
- Lean: there is no formalization. Mathlib has no Borel–Serre compactification and no boundary
  cohomology of arithmetic groups.
