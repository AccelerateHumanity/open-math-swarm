# The equivariant Schur LPP inequality (arXiv:2607.03116, Conjecture 1.15): proof (route B)

**Source.** P. L. Guo, M. Kang, J. Liu, *A Lam–Postnikov–Pylyavskyy inequality for hybrid Grothendieck polynomials*, arXiv:2607.03116, Conjecture 1.15.

**Verdict.** Claimed proof: the conjecture is true. The proof uses two published theorems of Baumann–Kamnitzer–Knutson on MV cycles (quoted in Section 4) and standard intersection theory. It is not refereed and not formalized; `draft.lean` contains only the statement.

**Relation to other work.** The degeneration of Y(λ)×Y(μ) in the Beilinson–Drinfeld Grassmannian is from Guo–Kang–Liu–Xiong, arXiv:2610.34607, who use it for non-equivariant stable Grothendieck polynomials; they do not treat the equivariant statement. Route A of this project reached the same overall proof at the same time. The degeneration-plus-general-position argument (Sections 2, 3, 5) was found here before route A's text was read. Section 4 here is different from route A's: it needs neither the Temperley–Lieb basis nor uniqueness of perfect bases. The short dimension count in Step 2 of Section 5 is taken from route A; my original count is given after it as a second proof.

## 1. Statement and notation

k ≥ 1, x = (x_1,…,x_k), α_i = y_{i+1} − y_i, and for ℓ(λ) ≤ k

    s_λ(x;y) = Σ_T Π_{(i,j)∈λ} (x_{T(i,j)} − y_{T(i,j)+j−i}),

over semistandard T with entries in [k]; s_λ = 0 if ℓ(λ) > k.

**Theorem 1.** For all partitions λ, μ, the coefficients of s_{λ∨μ}s_{λ∧μ} − s_λs_μ in the basis {s_ν(x;y)} are polynomials in the α_i with nonnegative integer coefficients.

If ℓ(λ) > k or ℓ(μ) > k, then ℓ(λ∨μ) > k and both products are 0. Otherwise fix m ≥ λ_1+μ_1 and n = k+m. The s_ν with ν ⊆ m^k form a Z[y]-basis of the symmetric polynomials of degree ≤ m in each x_i, and both products lie in that space.

The torus T of diagonal matrices acts on C^n with basis e_1,…,e_n; name characters so that c_1^T(Ce_j) = −y_j. So Hom(Ce_i,Ce_j) has class y_i − y_j, which is a sum of α's when j ≤ i. B = matrices preserving every F_i = span(e_1,…,e_i); N^- = unipotent matrices e_j ↦ e_j + span(e_l : l > j).

For ν ⊆ m^k put J_ν = {ν_i+k+1−i} (a k-subset of [n]), C_ν = [n]∖J_ν (an m-subset), e_J = span(e_j : j∈J). In Gr = Gr(k,n), with tautological sequence 0→S→C^n→Q→0:
Y(ν) = closure of N^- e_{J_ν}, codimension |ν|; X(ν) = closure of B e_{J_ν}, dimension |ν|.

*Standard facts.* With x_i the negatives of the Chern roots of S, s_ν(x;y) ↦ [Y(ν)] ∈ H_T(Gr) for ν ⊆ m^k, and ∫[Y(ν)][X(ρ)] = δ_{νρ}. (Sign check, ν=(1): Y(1) is the zero locus of det S → det F_k, of class Σx_i − (y_1+…+y_k) = s_{(1)}.)

Hence for a symmetric P of degree ≤ m in each x_i, with P = Σ c_ν s_ν(x;y),

    c_ν = ∫_Gr P·[X(ν)].                                                       (1)

## 2. A functional on cycles

On 𝒢 = Gr(2k, C^n⊗C²) let T act through C^n, and let 𝒬 be the quotient bundle, of rank 2m. For a T-stable cycle Z in 𝒢 and ν ⊆ m^k put

    c_ν(Z) = ∫_{X(ν)×Z} c_{2km}(Hom(S,𝒬)) ∈ Z[y].                              (2)

It is additive in Z.

## 3. Degeneration

For s∈C let R_s = C[t]/(t(t−s)), with basis 1,t, so C^n⊗R_s = C^n⊗C². For s ≠ 0, evaluation at t=0 and t=s gives R_s = C×C. Let 𝒴_{λ,μ} ⊂ A¹×𝒢 be the closure of

    {(s, V_1⊕V_2 ⊂ C^n⊗R_s) : s≠0, V_1∈Y(λ), V_2∈Y(μ)}.

It is integral, hence flat over A¹, and T-stable, with T acting trivially on A¹. So the equivariant class of its fibre does not depend on s, and neither does c_ν of the fibre. For s ≠ 0 the bundle 𝒬 is Q_1⊕Q_2. On Gr×Gr the section S_1→C^n→Q_2 of Hom(S_1,Q_2) vanishes exactly, and transversally, on the diagonal; hence the push-forward to the first factor of [Gr×Y(λ)]·c_{km}(Hom(S_1,Q_2)) is [Y(λ)]. Doing this for both summands, (1) and (2) give

    c_ν(𝒴_{λ,μ,0}) = coefficient of s_ν(x;y) in s_λ(x;y)s_μ(x;y).              (3)

**Lemma 2.** Every component Z of 𝒴_{λ,μ,0} has dimension d = 2km−|λ|−|μ| and is stable under T and N^-(R_0).

*Proof.* Dimension: flatness. For s ≠ 0, N^-(R_s) = N^-×N^- preserves Y(λ)×Y(μ). Each element of N^-(R_0) is the value at s=0 of an element of N^-(C[t]) (lift the entries), which acts on the whole family. So N^-(R_0) preserves the fibre at 0; being connected, it preserves each component. The same holds for T. ∎

## 4. The difference of the special fibres is effective

**Proposition 3.** [𝒴_{λ∨μ,λ∧μ,0}] − [𝒴_{λ,μ,0}] is a nonnegative combination of d-dimensional subvarieties of 𝒢.

*Input.* Let 𝔅 be the MV basis of L(2ω_m) (closures of its cycles are varieties of the type in question), and m : L(ω_m)⊗L(ω_m) → L(2ω_m) the projection with v⊗v ↦ v on highest weight vectors.

 - [BKK, Thm 5.2]: MV bases are perfect: e_i b = ε_i(b) ẽ_i b + (terms b' with ε_i(b') < ε_i(b)−1), ẽ_i is injective where nonzero, and the highest weight vector is in the basis.
 - [BKK, Lemma 7.10]: for MV cycles Z_1, Z_2 the coefficient of Z in m([Z_1]⊗[Z_2]) is the multiplicity of Z in the fibre at 0 of the closure of Z_1×Z_2×(A¹∖0) in the Beilinson–Drinfeld Grassmannian.

Under Gr(k,n) = Gr^{ω_m} (lattices tL_0 ⊂ L ⊂ L_0 with dim L_0/L = m), Y(ν) is the closure of the MV cycle of weight ε_{C_ν} = Σ_{j∈C_ν} ε_j, and the family of Section 3 is the Beilinson–Drinfeld one. L(ω_m) = Λ^m C^n; its perfect basis is v_C (|C|=m) with e_i v_C = v_{C∖{i+1}∪{i}} if i∉C∋i+1, and 0 otherwise (weight spaces are lines, and the scalars are fixed by the perfect condition). Lemma 7.10 is about the open part in the semi-infinite orbit of weight γ = ε_{C_λ}+ε_{C_μ}; the rest of the fibre lies in orbits of weights γ' > γ, whose intersection with the closure of Gr^{2ω_m} has dimension ⟨ρ,2ω_m−γ'⟩ < d, so it contributes no component. ([BKK] uses the Grassmannian of the Langlands dual of a simply connected group. The components of the GL_n Grassmannian used here have the same reduced structure as those of PGL_n.)

Write u_{C,D} = m(v_C⊗v_D). It is symmetric in C, D, because L(2ω_m) lies in Sym². With C_λ = {c_1<…<c_m} and C_μ = {d_1<…<d_m} we have C_{λ∨μ} = {min(c_j,d_j)} and C_{λ∧μ} = {max(c_j,d_j)}. So Proposition 3 follows from:

**Lemma 4.** Let 𝔅 be a perfect basis of L(2ω_m). For m-subsets C, D of [n] put J = {min(c_j,d_j)}, M = {max(c_j,d_j)}. Then u_{C,D} and δ_{C,D} := u_{J,M} − u_{C,D} have nonnegative coefficients in 𝔅.

*Proof.* Downward induction on the weight γ = ε_C+ε_D = ε_J+ε_M. At the highest weight C=D=J=M={1,…,m}, and u is the highest weight vector. Let γ be lower. All weights of L(2ω_m) satisfy −2 ≤ ⟨γ,h_i⟩ ≤ 2.

*Case A: ⟨γ,h_i⟩ = −2 for some i.* All of C, D, J, M contain i+1 and not i. Then e_i^{(2)} is injective on this weight space, and e_i^{(2)}b = ẽ_i²b for b∈𝔅 (here ε_i(b)=2; apply the perfect condition twice). So x has nonnegative coefficients iff e_i^{(2)}x has. And e_i^{(2)}u_{C,D} = u_{C',D'}, where ' replaces i+1 by i. This replacement preserves order in the sets, so it commutes with forming J and M. Use induction.

*Case B: ⟨γ,h_i⟩ ≥ −1 for all i.* Then ε_i ≤ 1 on this weight space (ε_i=2 would give the weight γ+2α_i with ⟨·,h_i⟩ ≥ 3), so e_ib = ẽ_ib if ε_i(b)=1 and e_ib = 0 if ε_i(b)=0. Every b∈𝔅 of weight γ has some ε_i(b)=1, since a vector killed by all e_i has highest weight. As ẽ_i is injective, the coefficient of b in x is the coefficient of ẽ_ib in e_ix. So it is enough that e_iu_{C,D} and e_iδ_{C,D} are nonnegative for all i. Since ⟨γ,h_i⟩ ≥ −1, at most one of C, D contains i+1 and not i. So e_iu_{C,D} is 0 or a single u_{C',D'}, nonnegative by induction. For δ, claim:

   (∗) if e_iu_{C,D} = u_{C',D'} ≠ 0, then e_iu_{J,M} = u_{J',M'} with {J',M'} the min/max pair of (C',D').

Given (∗), e_iδ_{C,D} is δ_{C',D'}; and if e_iu_{C,D} = 0, then e_iδ_{C,D} = e_iu_{J,M} is 0 or some u. Both are nonnegative by induction.

*Proof of (∗).* Say D contains i+1 and not i, and D' = D∖{i+1}∪{i}, C'=C. Let d_b = i+1.
   1. C contains neither i nor i+1. Then replacing d_b by i changes no comparison d_b versus c_b, so the element i+1 of J or M becomes i, and that set does not contain i.
   2. C contains i, not i+1; c_a = i. If a=b: position a is (i,i+1), so i∈J, i+1∈M, and M ∌ i; after replacement J and M both have i there. If b>a: d_a<i and c_b>i+1, so i∈M and i+1∈J. If b<a: d_a>i+1 and c_b<i, so i∈J and i+1∈M. In both cases i and i+1 are in different sets, and the replacement changes no comparison.
   3. C contains i and i+1; c_a=i, c_{a+1}=i+1. If b=a: position a is (i,i+1), and at a+1 we have d_{a+1}>i+1, so i,i+1∈J and i+1∈M; replacement turns the i+1 of M into i. If b=a+1: d_a<i, so i∈M, and position a+1 is (i+1,i+1); after replacement it is (i+1,i), so M keeps i,i+1 and the i+1 of J becomes i. If b<a or b>a+1: i and i+1 of C lie in the same one of J, M (in J if b<a, in M if b>a+1), d_b lies in the other one, and the replacement changes no comparison.
   4. C contains i+1 and not i: excluded, this is Case A. ∎

`joinmeet_perfect.py` checks the combinatorial claims of Cases A and B for all C, D, i with n ≤ 8 (116510 cases, no failure).

## 5. Positivity of c_ν(Z)

**Proposition 5.** Let Z ⊂ 𝒢 = Gr(2k, C^n⊗R_0) be closed, irreducible, stable under T and N^-(R_0). Then c_ν(Z) is a polynomial in the α_i with nonnegative integer coefficients, for every ν ⊆ m^k.

*Proof.* **Step 1.** c_ν(Z) is homogeneous of degree a = 2km−dim Z−|ν| (zero if a<0). Scalar matrices in T act trivially on X(ν)×Z and on Hom(S,𝒬), so c_ν(Z) is a polynomial in differences of the y_j, i.e. in α_1,…,α_{n−1}.

**Step 2.** Let B(R_0) be the group of upper triangular matrices in GL_n(R_0), and

    𝒥 = {(g,V,K) : g∈GL_n(R_0), V∈X(ν), K∈Z, g(V)⊂K},   ℐ = 𝒥 ∩ {g∈B(R_0)},

where V ⊂ C^n ⊂ C^n⊗R_0. An element g is the same as its restriction to C^n, an element of an open subset of Hom(C^n,C^n⊗R_0). For fixed (V,K) the condition g(V)⊂K is linear in that restriction and has codimension 2km. So 𝒥 is empty or irreducible of dimension dim GL_n(R_0)+dim Z+|ν|−2km. The map N^-(R_0)×ℐ → 𝒥, (u,b,V,K) ↦ (ub,V,uK), is well defined because Z is N^-(R_0)-stable, and it is an open immersion because N^-(R_0)×B(R_0)→GL_n(R_0) is one. So ℐ is empty or

    dim ℐ = dim B(R_0)+dim Z+|ν|−2km.                                          (4)

**Step 3.** Let 𝔹 = (P^M)^{n−1} with M ≥ a and hyperplane classes h_1,…,h_{n−1}. Let L_j = O(−h_1−…−h_{j−1}) and E = ⊕L_j. Replacing C^n by E, i.e. y_j = h_1+…+h_{j−1} and α_i = h_i, turns X(ν)×Z into a bundle W→𝔹. The image of c_ν(Z) in H^*(𝔹) is the push-forward of c_{2km}(Hom(S,𝒬)) from W. So for r_1+…+r_{n−1} = a, the coefficient of Πα_i^{r_i} in c_ν(Z) is

    ∫_{W'} c_{2km}(Hom(S,𝒬)),    W' = restriction of W to 𝔹' = ΠP^{r_i},       (5)

and W' is a projective variety of dimension |ν|+dim Z+a = 2km, the rank of the bundle.

Let Γ = H^0(𝔹, ⊕_{j≤i} Hom(L_i,L_j)⊗R_0). For j ≤ i, Hom(L_i,L_j) = O(h_j+…+h_{i−1}) is globally generated, so at each p∈𝔹 evaluation maps Γ onto the upper triangular matrices over R_0. The diagonal entries of φ∈Γ are constants in R_0; let Γ° ⊂ Γ be the nonempty open set where they are all units. For φ∈Γ°, φ_p∈B(R_0) for every p. By (4) and surjectivity of evaluation, the set of (φ,w), with φ∈Γ° and w=(p,V,K)∈W' such that φ_p(V)⊂K, is empty or has dimension

    dim Γ + dim 𝔹' + dim Z + |ν| − 2km = dim Γ.

So for general φ there are finitely many such w. They are the zeros of the section S→E→E⊗R_0→𝒬 (middle map φ) of Hom(S,𝒬) on W'. A section of a bundle of rank dim W' with finite zero scheme has top Chern number equal to the sum of the multiplicities of its zeros, all positive (Fulton, *Intersection Theory*, Prop. 14.1 and 7.1). So (5) is ≥ 0. ∎

*Second proof of the dimension bound (independent of Step 2).* Fix diagonal units a_i and let V have jump set I (those i with V∩F_i ≠ V∩F_{i−1}), so V has a basis v_i ∈ e_i+F_{i−1}, i∈I. If φ_p(V)⊂K then K contains an element of e_i⊗a_i+F_{i−1}⊗R_0 for each i∈I. Take K an R_0-submodule of dimension 2k, as all points of 𝒴_{λ,μ,0} are. Then gr_iK is an R_0-submodule of R_0 containing a unit for i∈I, so gr_iK = R_0 for i∈I and 0 for i∉I. Such K form S_I = N^+(R_0)(e_I⊗R_0), of dimension 2|κ|, where I = J_κ. The conditions on the strictly upper part of φ_p then have codimension Σ_{i∈I}2#{j<i : j∉I} = 2|κ|. The locus of free quotients K is the homogeneous space GL_n(R_0)/P(R_0), smooth of dimension 2km, open in the submodules on whose quotient t has rank ≤ m. N^-(R_0)-orbits are transversal to S_I in it, because 𝔫^-(R_0) and the Lie algebra of N^+(R_0), together with the stabilizer's conjugate of 𝔱(R_0), span 𝔤𝔩_n(R_0). So dim(Z∩S_I) = dim Z−2km+2|κ| if nonempty. The V∈X(ν) with jump set I form a B-orbit of dimension |κ| ≤ |ν|. In total the incidence set has dimension ≤ dim Γ+a+|κ|+(dim Z−2km+2|κ|)−2|κ| = dim Γ+|κ|−|ν| ≤ dim Γ.

## 6. End of the proof

By Proposition 3, [𝒴_{λ∨μ,λ∧μ,0}] = [𝒴_{λ,μ,0}] + Σ_Z a_Z[Z] with a_Z ≥ 0, where every Z with a_Z > 0 is a component of 𝒴_{λ∨μ,λ∧μ,0}. By (3), the coefficient of s_ν in s_{λ∨μ}s_{λ∧μ} − s_λs_μ is Σ_Z a_Z c_ν(Z). By Lemma 2 and Proposition 5 it has nonnegative integer coefficients as a polynomial in the α_i. This proves Theorem 1. ∎

*Example.* k=1, λ=μ=(1): (x−y_1)² = (x−y_1)(x−y_2)+α_1(x−y_1).

## 7. Computations (not used in the proof)

`exact_tl.py k n` (needs python-flint) computes, exactly in Z[α_1,…,α_{n−1}], all products s_λs_μ for λ,μ in the box (n−k)^k, expanded by localization at the fixed points of Gr(k,n). It tests all monomials of all differences. It also computes the Temperley–Lieb components F_{τ,D} (the classes of the individual cycles Z according to arXiv:2610.34607), and checks that every product is the sum of its compatible components.

| (k,n) | pairs λ≠μ | negative | nonzero coefficients of the F_{τ,D} | negative |
|---|---|---|---|---|
| (1,5) | 10 | 0 | 22 | 0 |
| (2,4) | 15 | 0 | 31 | 0 |
| (2,5) | 45 | 0 | 101 | 0 |
| (3,5) | 45 | 0 | 101 | 0 |
| (2,6) | 105 | 0 | 272 | 0 |
| (3,6) | 190 | 0 | 531 | 0 |

These sizes are within the range the authors already checked for the differences (n ≤ 7); the test of the individual components is what is new. Route A tested larger boxes under specializations of the α_i.

## 8. What remains uncertain

- The proof depends on [BKK, Thm 5.2 and Lemma 7.10], which I read in the arXiv version, and on the translation between their conventions and Grassmannians of GL_n (Section 4). This is the point a referee should check first. The numerical test of the F_{τ,D} supports it.
- Fulton's propositions and the identification of factorial Schur polynomials with equivariant Schubert classes are quoted from memory as standard facts.
- Prior art: web searches and the project's lookup found no earlier proof or disproof. Zenodo, the Palomar registry and Semantic Scholar could not be opened. Issue 194 of 1337isnot1337/solved-conjectures ("Guo–Kang–Liu's conjecture", open, 2026-11-21) names both arXiv:2607.03116 and arXiv:2610.34607. Its text could not be read, so it may concern this conjecture or the Grothendieck one; it must be read before any claim of priority.
- The argument does not address Conjecture 1.14 (vexillary case).

## References

- P. L. Guo, M. Kang, J. Liu, arXiv:2607.03116.
- P. L. Guo, M. Kang, J. Liu, R. Xiong, *A proof of the Grothendieck join–meet positivity*, arXiv:2610.34607.
- [BKK] P. Baumann, J. Kamnitzer, A. Knutson, *The Mirković–Vilonen basis and Duistermaat–Heckman measures*, Acta Math. 227 (2021), arXiv:1905.08460.
- T. Lam, A. Postnikov, P. Pylyavskyy, arXiv:math/0502446.
- W. Graham, *Positivity in equivariant Schubert calculus*, Duke Math. J. 109 (2001) (background, not opened).
- W. Fulton, *Intersection Theory*, 2nd ed. (from memory).
