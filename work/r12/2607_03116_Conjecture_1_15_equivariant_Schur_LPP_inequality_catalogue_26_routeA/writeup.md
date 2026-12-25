# The equivariant Schur LPP inequality (Conjecture 1.15 of arXiv:2607.03116): a proof

**Source.** P. L. Guo, M. Kang, J. Liu, *A Lam–Postnikov–Pylyavskyy inequality for hybrid Grothendieck polynomials*, arXiv:2607.03116, Conjecture 1.15.

**Verdict.** Claimed proof: the conjecture is true, in a stronger form (Theorem 2). The proof is conditional only on published theorems, quoted in Section 7. It has not been refereed, and it is not formalized in Lean (only the statement is, in `draft.lean`).

**Credit.** The degeneration used here (Beilinson–Drinfeld fusion, and the comparison of the MV basis with the Temperley–Lieb basis) is the one introduced by Guo, Kang, Liu and Xiong in arXiv:2610.34607 for the non-equivariant Grothendieck statement. That paper does not treat the equivariant statement. New here: that degeneration is torus-equivariant, and the resulting effective cycles have Graham-positive expansions (Sections 3 and 5).

## 1. Statement

Fix k ≥ 1, x = (x_1,…,x_k), y = (y_1,y_2,…), α_i = y_{i+1} − y_i. For a partition λ with at most k rows

    s_λ(x;y) = Σ_T Π_{(i,j)∈λ} (x_{T(i,j)} − y_{T(i,j)+j−i}),   T semistandard with entries in [k],

and s_λ = 0 if λ has more than k rows. The s_ν(x;y), ℓ(ν) ≤ k, form a basis of Z[y][x]^{S_k} over Z[y].

**Theorem 1.** For all partitions λ, μ, the coefficients D_ν in s_{λ∨μ}s_{λ∧μ} − s_λ s_μ = Σ_ν D_ν s_ν(x;y) are polynomials in the α_i with nonnegative (integer) coefficients.

If λ or μ has more than k rows then so has λ∨μ, and both products are 0. So assume both have at most k rows.

**Notation.** Choose m ≥ λ_1+μ_1 and put n = k+m. For ν ⊆ m^k let J_ν = {ν_i + k+1−i : 1≤i≤k} ⊂ [n] and C_ν = [n] \ J_ν, so |C_ν| = m. T = (C^*)^n acts on C^n = ⊕ C e_j, and we name the characters so that c_1^T(C e_j) = −y_j. N^- ⊂ GL_n is the unipotent group of maps e_j ↦ e_j + (span of e_l, l>j), and B is the group of maps preserving every span(e_1,…,e_j). In Gr(k,n) let e_J = span(e_j : j∈J), let Y(ν) be the closure of N^- e_{J_ν} (codimension |ν|), and let X(ν) be the closure of B e_{J_ν} (dimension |ν|).

*Facts.* s_ν(x;y) restricts to [Y(ν)]^T under x ↦ y_J at the fixed point e_J; equivalently x_i are the negatives of the Chern roots of the tautological subbundle S'. For instance at J_ν the normal weights of Y(ν) are y_j − y_l (j∈J_ν, l∉J_ν, l<j), and their product is s_ν(y_{J_ν};y) by the vanishing theorem. Also ∫[Y(ν)][X(ρ)] = δ_{νρ}. If ν ⊄ m^k then s_ν ↦ 0.

A pair (τ,D) consists of D ⊂ [n] and a noncrossing perfect matching τ of a set A ⊂ [n]\D with 2|D|+|A| = 2m. It is *compatible* with (C,C') if D = C∩C', A = C△C', and each arc of τ joins C\C' to C'\C. Write 𝒞(C,C') for the set of compatible pairs.

**Theorem 2 (stronger).** There are F_{τ,D} ∈ Z[y][x]^{S_k} with s_λ s_μ = Σ_{(τ,D)∈𝒞(C_λ,C_μ)} F_{τ,D} for all λ, μ ⊆ m^k. For every ν ⊆ m^k, the coefficient of s_ν in F_{τ,D} has nonnegative coefficients in the α_i.

**Lemma 1.** 𝒞(C_λ,C_μ) ⊆ 𝒞(C_{λ∨μ},C_{λ∧μ}).
*Proof.* Write C_λ = {c_1<…<c_m}, C_μ = {d_1<…<d_m}. Then C_{λ∨μ} = {min(c_j,d_j)} and C_{λ∧μ} = {max(c_j,d_j)} (columns λ'_j give c_j = k+j−λ'_j). Let h(x) = #(C_λ∩[1,x]) − #(C_μ∩[1,x]). Since #(C_{λ∨μ}∩[1,x]) = max of the two counts and #(C_{λ∧μ}∩[1,x]) = min, intersection and symmetric difference are unchanged, and a∈A lies in C_{λ∨μ} iff |h| increases at a. Let (a<b) be an arc of a compatible τ. The points of A strictly between a and b are matched among themselves, so h has the same value before a and after b, and the same value after a and before b. Hence |h| increases at exactly one of a and b. ∎

Theorem 2 and Lemma 1 give Theorem 1: the difference is Σ F_{τ,D} over 𝒞(C_{λ∨μ},C_{λ∧μ}) \ 𝒞(C_λ,C_μ). All ν that occur have ν_1 ≤ λ_1+μ_1 ≤ m (x_1-degree), so they lie in m^k.

## 2. Schur polynomials as integrals

For symmetric P(x) of degree ≤ m in each variable, Lagrange interpolation gives

    P(x) = Σ_{|J|=k} P(y_J) Π_i Π_{l∉J}(x_i − y_l) / Π_{j∈J, l∉J}(y_j − y_l).      (1)

The tangent weights at e_J are y_j − y_l (j∈J, l∉J), and the quotient bundle Q has roots −y_l (l∉J) there. For P = s_λ, λ⊆m^k, localization turns (1) into an identity of polynomials in x and y:

    s_λ(x;y) = ∫^T_{Y(λ)} Π_{i=1}^k Π_{q root of Q} (x_i + q).                         (2)

For a T-stable cycle Z on Gr(2k,2n) = Gr(2k, C^n⊗C^2) (T acting through C^n), with rank-2m quotient bundle Q, put

    F(Z) = ∫^T_Z Π_{i=1}^k Π_{q root of Q} (x_i + q) ∈ Z[y][x]^{S_k}.                  (3)

## 3. The equivariant degeneration

For s∈C let R_s = C[t]/(t(t−s)), with basis 1, t. Then C^n⊗R_s is identified with C^n⊗C^2, T-equivariantly (T fixes t). For s≠0 evaluation at t=0 and t=s gives R_s = C×C. Let 𝒴_{λ,μ} ⊂ A^1×Gr(2k, C^n⊗C^2) be the closure of

    {(s, V_1⊕V_2 ⊂ C^n⊗R_s) : s≠0, V_1∈Y(λ), V_2∈Y(μ)}.

It is irreducible, T-stable and flat over A^1, and proper over A^1. Its fibres have pure dimension d = 2km−|λ|−|μ|. T fixes the coordinate s, so the class [𝒴_s]^T in H^T_*(Gr(2k,2n)) does not depend on s. For s≠0 the quotient bundle is Q_1⊕Q_2, so (2) gives

    F([𝒴_{λ,μ,0}]) = s_λ(x;y) s_μ(x;y).                                               (4)

**Stability.** The groups N^-(R_s) form a smooth group scheme over A^1 with connected fibres (as a scheme, an affine bundle). For s≠0, N^-(R_s) = N^-×N^- preserves Y(λ)×Y(μ). Every element of N^-(R_0) extends to a section over A^1, so N^-(R_0) preserves 𝒴_{λ,μ,0}. As N^-(R_0) and T are connected, **each irreducible component of 𝒴_{λ,μ,0} is stable under T and N^-(R_0)**.

## 4. The cycle of the special fibre

**Proposition 3 (cf. arXiv:2610.34607, Prop. 3.7).** There are distinct irreducible d-dimensional varieties Z_{τ,D} ⊂ Gr(2k, C^n⊗R_0), depending only on (τ,D), with [𝒴_{λ,μ,0}] = Σ_{(τ,D)∈𝒞(C_λ,C_μ)} [Z_{τ,D}] for all λ, μ ⊆ m^k.

*Proof.* Let L_0 = C[[t]]^n. Then V = L/tL_0 identifies Gr(k,n) with the orbit Gr^{ω_m} of lattices tL_0⊂L⊂L_0 with dim L_0/L = m, and Y(λ) is the closure of the MV cycle of weight ε_{C_λ} (the fixed point e_{J_λ} corresponds to t^{ε_C}L_0). In the same way 𝒴_{λ,μ} is the closure of Y(λ)×Y(μ)×(A^1\0) in the Beilinson–Drinfeld Grassmannian. By [BKK, Lemma 7.10] the multiplicity in [𝒴_{λ,μ,0}] of an MV cycle Z of L(2ω_m) is the coefficient of the MV basis vector [Z] in m([Y(λ)]⊗[Y(μ)]), where m: L(ω_m)⊗L(ω_m)→L(2ω_m) is the projection normalized on highest weight vectors. (Lemma 7.10 concerns the open part in the semi-infinite orbit S_-^γ, γ = ε_{C_λ}+ε_{C_μ}. The boundary meets the closure of Gr^{2ω_m} only in the orbits S_-^{γ'}, γ'>γ, in dimension ⟨ρ,2ω_m−γ'⟩ < d, so it contributes no component. [BKK] is written for the Langlands dual of a simply connected group; the relevant components of the Grassmannian of GL_n and of PGL_n have the same reduced structure, so it applies.) It remains to identify the MV bases.

(a) L(ω_m) = Λ^m C^n. The MV basis is perfect [BKK, Thm 5.2], all ε_i ≤ 1, and weight spaces are lines, so it is the standard basis v_C, with e_i v_C = v_{C∖{i+1}∪{i}} if i∉C∋i+1, and 0 otherwise.

(b) *A Temperley–Lieb model of L(2ω_m).* Let V have basis F_{τ,D}, over all pairs (τ,D), and let Φ: Λ^m⊗Λ^m→V, v_C⊗v_{C'} ↦ Σ_{𝒞(C,C')} F_{τ,D}. Φ is surjective: for given (τ,D) let C (resp. C') be D together with the left (resp. right) endpoints of τ. If (σ,D)∈𝒞(C,C'), the number of arcs of σ open at position x is at least |#C∩[1,x] − #C'∩[1,x]|, which is the number of arcs of τ open at x; equality for all x forces σ=τ. So Φ is unitriangular for the order by total arc length. Give position j the symbol 2, 1, 0 according to j∈D, j∈A, or neither. Define E_i on V by the symbols at (i,i+1):

 - (0,2): E_iF = 2F' + ΣF''. F' has the new arc (i,i+1). The F'' run over the arcs (a,b) of τ that can be cut and reconnected without crossings to i and i+1.
 - (1,1) with arc (i,i+1): E_iF = the element with symbols (2,0), arc deleted. (1,1) without that arc: E_iF = 0.
 - (0,1) and (1,2): E_iF = the element with symbols (1,0), resp. (2,1), the arc end moved.
 - All other cases: E_iF = 0.

Then E_iΦ = Φe_i. The cases (0,1), (1,2) are immediate. For (1,1) with i∈C\C', i+1∈C'\C, we have e_i(v_C⊗v_{C'}) = v_C⊗v_{C'∖{i+1}∪{i}}, and compatible matchings containing the arc (i,i+1) correspond bijectively to matchings of the rest. If i, i+1 both lie in C\C', both sides are 0, since no compatible matching contains that arc. For (0,2), e_i(v_C⊗v_{C'}) is a sum of two terms. Matchings with the arc (i,i+1) are compatible with both terms (coefficient 2). A matching with arcs from i to a and from i+1 to b is compatible with exactly one of the two, and joining a to b gives a bijection with pairs (τ compatible with (C,C'), reconnectable arc of τ). By the mirror symmetry i↔i+1 the f_i also descend to V, so V is a quotient gl_n-module of Λ^m⊗Λ^m. Its weight space with given (D,A), |A|=2p, has dimension the Catalan number Cat(p), which is the number of standard tableaux of shape (2^p), hence the weight multiplicity in L(2ω_m). So V ≅ L(2ω_m) and Φ = m. (This is the standard statement on products of two minors; cf. Lam arXiv:1404.3317, Thm 3.1.)

(c) *The basis {F_{τ,D}} is perfect* in the sense of [BKK, Def. 2.1], by the formulas in (b): ε_i = 2 for (0,2); ε_i = 1 for (0,1), (1,2) and (1,1) with arc; ε_i = 0 otherwise. ẽ_iF is F' for (0,2) and E_iF in the other nonzero cases. ẽ_i is injective where nonzero, and the F'' have ε_i = 0.

(d) *L(2ω_m) has only one perfect basis* (arXiv:2610.34607, Thm B.2; argument repeated here). Let 𝔅, 𝔅' be perfect bases and ψ: 𝔅→𝔅' the crystal isomorphism (Berenstein–Kazhdan; see [BKK, Remark 5.3]). Show ψ(b)=b by downward induction on the weight γ of b, starting at the highest weight. All weights satisfy −2≤⟨γ,h_i⟩≤2. If ⟨γ,h_i⟩=−2 for some i, then ε_i(b)=ε_i(ψ(b))=2, so e_i^{(2)}b = ẽ_i²b = ẽ_i²ψ(b) = e_i^{(2)}ψ(b) by induction, and e_i^{(2)} is injective on that weight space. Otherwise ε_i ≤ 1 for all i on that weight space, so e_ib = ẽ_ib = ẽ_iψ(b) = e_iψ(b) for all i. Thus b−ψ(b) is killed by all e_i, and it is 0 because γ is not the highest weight.

By [BKK, Thm 5.2] the MV basis of L(2ω_m) is perfect, so it equals {F_{τ,D}}. Let Z_{τ,D} be the closure of the corresponding MV cycle. ∎

Put F_{τ,D} := F(Z_{τ,D}). Then (4) and Proposition 3 give the first claim of Theorem 2. Every Z_{τ,D} occurs in some 𝒴_{λ,μ,0} (part (b)), so by Section 3 it is stable under T and N^-(R_0).

## 5. Positivity

**Proposition 4.** Let Z ⊂ Gr(2k, C^n⊗R_0) be closed, irreducible, and stable under T and N^-(R_0). For ν⊆m^k the coefficient D_ν^Z of s_ν(x;y) in F(Z) has nonnegative coefficients in the α_i.

*Proof.* **Step 1: an intersection number.** Send F(Z) to H_T(Gr(k,n)) (x_i = negatives of the roots of S'). The classes s_ν with ν⊆m^k go to [Y(ν)] and the others to 0. Pairing with [X(ν)] gives

    D_ν^Z = ∫^T_{Z×X(ν)} c_{2km}( Hom(S', Q) ),                                         (5)

with S' from Gr(k,n) and Q from Gr(2k,2n). So D_ν^Z is homogeneous of degree a = 2km − dim Z − |ν| in y. Scalars in T act trivially on the space and the bundle in (5), so D_ν^Z depends only on differences of the y_j, i.e. it is a polynomial in α_1,…,α_{n−1}.

**Step 2: expected dimension.** Let G(R_0) = GL_n(R_0) and let B(R_0) be its subgroup of upper triangular matrices, an open subset of 𝔟⊗R_0. View S' ⊂ C^n ⊂ C^n⊗R_0. Put

    𝒥 = {(g,V,S') ∈ G(R_0)×Z×X(ν) : g(S') ⊂ V},   ℐ = 𝒥 ∩ {g∈B(R_0)}.

An element g is determined by its restriction to C^n, which can be any element of an open subset of Hom(C^n, C^n⊗R_0). The condition g(S')⊂V is linear in g, of codimension k·2m. So 𝒥 is open in a vector bundle over Z×X(ν): it is empty or irreducible of dimension dim G(R_0)+dim Z+|ν|−2km. Multiplication N^-(R_0)×B(R_0)→G(R_0) is an open immersion. As Z is N^-(R_0)-stable, (u,b,V,S')↦(ub,uV,S') identifies N^-(R_0)×ℐ with an open subset of 𝒥. Hence ℐ is empty or irreducible, with

    dim ℐ = dim B(R_0) + dim Z + |ν| − 2km.                                             (6)

**Step 3: a general section over a mixing space.** Let 𝔹 = (P^N)^{n−1} with N ≥ a, hyperplane classes h_1,…,h_{n−1}, and M_j = O(−h_1−…−h_{j−1}). Then c_1(M_j) = −y_j under y_1↦0, y_j↦h_1+…+h_{j−1}, that is α_l↦h_l. Replacing C^n by E = ⊕M_j gives bundles 𝒵, 𝒳_ν over 𝔹 with fibres Z, X(ν). By (5) the image of D_ν^Z in H^*(𝔹) is the push-forward of c_{2km}(Hom(S',Q)) from 𝒵×_𝔹𝒳_ν. Hence for r_1+…+r_{n−1} = a, with 𝔹' = ΠP^{r_l} ⊂ 𝔹 a product of linear subspaces, the coefficient of Πα_l^{r_l} in D_ν^Z is

    ∫_{(𝒵×𝒳_ν)|_{𝔹'}} c_{2km}(Hom(S',Q)).                                              (7)

Let Γ = H^0(𝔹, ⊕_{i≤j}Hom(M_j,M_i)⊗R_0), the "upper triangular" maps E→E⊗R_0. Each Hom(M_j,M_i) = O(h_i+…+h_{j−1}), i≤j, is globally generated (this is where the sign of the α's is used). So evaluation Γ→𝔟⊗R_0 is surjective at every p∈𝔹. The diagonal entries lie in H^0(O)⊗R_0 = R_0, so on the open set Γ°⊂Γ where all of them are units, φ_p∈B(R_0) for every p. By (6) and surjectivity of evaluation, the set of (φ,p,V,S') with φ∈Γ°, p∈𝔹', (V,S')∈(𝒵×𝒳_ν)_p and φ_p(S')⊂V is empty or of pure dimension dim Γ+dim 𝔹'+dim Z+|ν|−2km = dim Γ (as dim 𝔹' = a). So for general φ∈Γ° only finitely many (p,V,S') occur. They form the zero scheme of the section S'→E→E⊗R_0→Q (the middle map is φ) of the rank-2km bundle Hom(S',Q) on the variety (𝒵×𝒳_ν)|_{𝔹'}, whose dimension is 2km. So the zero scheme has the expected dimension 0 or is empty, and (7) is the sum of the local multiplicities of its points, all ≥ 0 (Fulton, *Intersection Theory*, Prop. 14.1 with Prop. 7.1). ∎

This proves Theorem 2, and with Lemma 1, Theorem 1. ∎

*Sign check.* For k=1, λ=μ=(1): (x−y_1)² = (x−y_1)(x−y_2) + α_1(x−y_1).

## 6. Computations

These are consistency checks; the proof does not use them.

- `scan.cpp` computes all structure constants of the s_λ(x;y) in the box m^k (factorial Pieri rule, integer arithmetic) for α_i specialized to 0 or powers of a large base, and tests the sign of every packed coefficient of the difference. `selftest.py` checks these constants at α_i=1 against the tableau formula at all fixed points: (k,n) = (1,5), (2,5), (3,6), (2,7), (3,7), no mismatch. `interp.py` checks the interpolation identity (1) for s_λ in 30 exact cases.
- One nonzero α_i (all choices): no negative coefficient for (k,n) = (2,11), (3,11), (3,12), (4,10), (5,10), (4,11), among others.
- Two nonzero α_i (all choices): none for (2,11), (3,10), (4,9), (5,9), among others. These runs detect only monomials supported on the chosen variables; they are not a check of all monomials at those n.
- **Test of Theorem 2.** With the F_{τ,D} obtained by unitriangular inversion, all relations s_λs_μ = ΣF_{τ,D} hold and every coefficient found is nonnegative, for all pairs of nonzero α_i with (k,n) = (2,5), (2,6), (3,6), (3,7), (4,7), (3,8), (4,8), (5,8), (2,9), and for 25 random specializations α_i∈{0,1,2^40} each with (3,6), (3,8), (4,8), (5,8).
- Earlier runs with 14-bit digits in 128-bit words, and with 24-bit digits, printed apparent negative coefficients. These were digit overflows: they disappeared with wider digits, and the program now flags values close to the digit bound.

To reproduce: `g++ -O3 -march=native -DW=16 -fopenmp scan.cpp -o scan; ./scan 4 8 2 0 24 tl; ./scan 4 8 3 25 40 tl` (arguments: k, n, mode, number of random runs, digit bits, TL test).

## 7. What the proof relies on, and what remains uncertain

Quoted results: [BKK] Baumann–Kamnitzer–Knutson, *The Mirković–Vilonen basis and Duistermaat–Heckman measures*, Acta Math. 227 (2021), arXiv:1905.08460, Theorem 5.2 (the MV basis is perfect), Lemma 7.10 (fusion multiplicities) and Remark 5.3 (uniqueness of the crystal, due to Berenstein–Kazhdan); standard facts on equivariant Schubert classes, localization, and Fulton's intersection theory. From arXiv:2610.34607 (a preprint) only the arguments repeated in Section 4 are used; its results on rational singularities are not needed.

The step most deserving a second look is the translation of conventions in Proposition 3 between [BKK] and Grassmannians of GL_n; the numerical test of Theorem 2 supports it.

Prior art: web searches on 25 December 2026 found no proof or disproof of Conjecture 1.15. Most GitHub queries of our lookup hit a rate limit, and Zenodo and the Palomar registry could not be opened, so earlier work there cannot be excluded. The text of issue 194 of 1337isnot1337/solved-conjectures ("Guo-Kang-Liu's conjecture") could not be read; a search of the files of that repository finds neither these authors nor arXiv:2607.03116.

## References

- P. L. Guo, M. Kang, J. Liu, arXiv:2607.03116.
- P. L. Guo, M. Kang, J. Liu, R. Xiong, *A proof of the Grothendieck join–meet positivity*, arXiv:2610.34607.
- P. Baumann, J. Kamnitzer, A. Knutson, arXiv:1905.08460.
- T. Lam, *Dimers, webs, and positroids*, arXiv:1404.3317.
- T. Lam, A. Postnikov, P. Pylyavskyy, arXiv:math/0502446.
- W. Graham, *Positivity in equivariant Schubert calculus*, Duke Math. J. 109 (2001) (background; not opened).
- W. Fulton, *Intersection Theory* (quoted from memory).
