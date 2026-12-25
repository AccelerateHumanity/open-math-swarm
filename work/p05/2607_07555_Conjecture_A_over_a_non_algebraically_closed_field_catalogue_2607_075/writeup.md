# Conjecture A of Børve–Horiatakis–Kalck over an arbitrary field

**Source.** E. D. Børve, D. Horiatakis, M. Kalck, *Magnitude of module categories*, arXiv:2607.07555 (BHK), Conjecture A.

**Statement.** Let k be any field and Λ = kQ/I (I admissible) a representation-finite bound path algebra of rank n = |Q_0|. Let χ(Λ-mod) be the sum of the entries of the inverse of the matrix (dim_k Hom_Λ(X,Y)), X, Y running over the indecomposables. Then (1) χ(Λ-mod) ≥ n; (2) χ(Λ-mod) = n iff Λ is special biserial.

**Verdict.** True over every field. The proof reduces the statement to the algebraically closed case, which is Enomoto's theorem (arXiv:2610.00413, Theorem 6.8). That theorem is used, not reproved.

**Reading of "special biserial".** BHK Definition 3.1 is phrased for a given presentation (Q,I). It has to be read as "Λ has a presentation satisfying (1), (2)", as Enomoto does (his Def. 4.22) and as BHK's own Prop. 3.3(1) requires. For the literal reading, (2) fails for trivial reasons: take α: x→y, a loop ρ at y, β: y→z and I = (ρ², βα − βρα). Here βα ∉ I and βρ ∉ I, so (Q,I) violates Def. 3.1(2), but replacing α by (1−ρ)α gives the string algebra with relations ρ² = 0, βα = 0, so χ = 3 = n.

**What was missing.** BHK Remark 1.8 uses that Aus(Λ) is a bound path algebra, i.e. that End(X)/rad End(X) = k for every indecomposable X. This is clear for algebraically closed k. For other fields it needs a proof (Theorem 1). One also needs descent of special biserial presentations (Theorem 3).

Conventions: modules are finite-dimensional left modules, paths are composed from right to left, rad is the radical (of an algebra or of a category), T_X = End(X)/rad End(X), t_X = dim_k T_X.

## Theorem 1. Let k be a field and Λ a representation-finite bound path algebra over k. Then T_X = k for every indecomposable Λ-module X.

**Step 1: the graded algebra B.** Let M be the sum of all indecomposables (one from each class), Γ = End_Λ(M)^op, G = ⊕_r rad^r Γ/rad^{r+1} Γ, and ε_X ∈ G_0 the idempotent of X. So proj Γ ≅ Λ-mod, and ε_X G ε_Y is, in degree r, rad^r(X,Y)/rad^{r+1}(X,Y).

* Since Λ-mod is a strict τ-category, so is proj G, and the radical layers of the almost split sequences are exact (Igusa–Todorov's Radical Layers Theorem; for all Artin algebras in Iyama, *The relationship between homological properties and representation theoretic realization of artin algebras*, §2.5 Theorem and Lemma 2.5.1). Hence X ↔ Gε_X preserves the terms of the right and left τ-sequences.
* Transport l(X) = length X to proj G. It is an additive function, and l(X) − l(θ⁻X) > 0 for every X with τ⁻X = 0. By Iyama, Theorem 3.3 (5)⇒(3), proj G ≅ mod B' for an Artin algebra B'. Its indecomposable projectives are the objects with τ⁺ = 0, i.e. the Gε_P with P indecomposable projective over Λ. By Morita theory, with e = Σ_P ε_P and B = eGe, the functor Hom_G(Ge, −) = e(−) is an equivalence proj G → B-mod.

(This argument is written out for any representation-finite Artin algebra in Chen–Guo, arXiv:2610.14638, proof of Theorem 1.1, Steps 1–2.) Consequently, with X^♯ = eGε_X:

(a) B is graded, B = ⊕_{r≥0} B_r, finite-dimensional, with B_0 = ∏_P T_P = k^n, because T_P = k for P projective over the split basic algebra Λ. So B is split basic with radical B_{>0}.
(b) The X^♯ are exactly the indecomposable B-modules, they are graded in degrees ≥ 0, and Hom_B(X^♯,Y^♯) = ε_X G ε_Y as graded spaces. It lives in degrees ≥ 0, and its degree-0 part is T_X if X = Y and 0 otherwise.
(c) Each component (ε_P G ε_X)_r of X^♯ is a vector space over the division ring T_X = (ε_X G ε_X)_0, acting by right multiplication, which commutes with B and preserves degrees. So its k-dimension is divisible by t_X.

**Step 2: an interval algebra.** Fix X, put t = t_X, and choose m with X^♯ supported in [0,m]. Graded B-modules supported in [0,m] are the modules over a finite-dimensional algebra C (upper triangular with blocks B_{s−r}, 0 ≤ r ≤ s ≤ m; see Enomoto, Prop. 5.4). Its diagonal is (k^n)^{m+1}, so C is split basic and triangular, hence of finite global dimension.

A graded indecomposable is indecomposable as a module, and two graded structures on an indecomposable differ by a shift (Gordon–Green, *Graded Artin algebras*, Thms 3.2 and 4.1). So the indecomposable C-modules are certain shifts Y^♯⟨a⟩, where N⟨a⟩_r = N_{r−a}. By (b), a nonzero map Y^♯⟨a⟩ → Z^♯⟨b⟩ has a ≥ b, with a = b only if it is an isomorphism. Write a = s(Y^♯⟨a⟩). Thus s strictly decreases along nonzero non-isomorphisms between indecomposable C-modules.

**Step 3: Ext^i_C(X^♯,X^♯) = 0 for i ≥ 1.** Suppose Ext^i_C(X^♯,X^♯) ≠ 0. Then Ext^1_C(Z,X^♯) ≠ 0 for some indecomposable summand Z of Ω^{i−1}X^♯. Along the minimal projective resolution every summand of a syzygy maps nontrivially by radical maps towards X^♯ (Z embeds in a projective term, each indecomposable projective summand of which maps nontrivially to the preceding syzygy, and so on), so s(Z) ≥ s(X^♯). By the Auslander–Reiten formula, Ext^1_C(Z,X^♯) ≠ 0 implies X^♯ is not injective and Hom_C(τ⁻X^♯,Z) ≠ 0, so s(τ⁻X^♯) ≥ s(Z). The almost split sequence starting at X^♯ gives s(X^♯) > s(τ⁻X^♯). Together s(X^♯) > s(X^♯), a contradiction.

**Step 4: Euler form.** As C is split of finite global dimension, ⟨U,V⟩ = Σ_i (−1)^i dim_k Ext^i_C(U,V) is an integer-valued bilinear form on K_0(C) = ℤ^{n(m+1)}, on which the class of U is its dimension vector. By (c), [X^♯] = t·v with v integral. By Step 3 and (b), ⟨X^♯,X^♯⟩ = dim End_C(X^♯) = t. So t = t²⟨v,v⟩, i.e. 1 = t⟨v,v⟩, and t = 1. ∎

(The hypothesis that Λ is split is used in (a) and in the integrality of the form in Step 4. Over ℝ, the species of type B_2 has T_X = ℂ for a projective X.)

## Theorem 2. Let K be the algebraic closure of k and Λ^K = K⊗Λ = KQ/(K⊗I). Then Λ^K is representation-finite, X ↦ X^K is a bijection on classes of indecomposables, and χ(Λ^K-mod) = χ(Λ-mod).

*Proof.* End(X^K) = K⊗End(X), and K⊗rad End(X) is a nilpotent ideal with quotient K by Theorem 1. So X^K is indecomposable. If X ≇ Y then Hom(X,Y) = rad(X,Y), and K⊗rad(End M) is a nilpotent ideal of End(M^K), so X^K ≇ Y^K. Moreover rad End(M^K) = K⊗rad End(M), which is nilpotent.

Source maps are preserved:

* If I is indecomposable injective, then so is I^K, and I^K → I^K/soc I^K is the base change of I → I/soc I, since rad Λ^K = K⊗rad Λ.
* If X is noninjective, let 0→X→E→W→0 be almost split, X = τW. Minimal projective presentations stay minimal, so τ(W^K) = (τW)^K. The class of the sequence spans the socle of the End(W)-module Ext^1(W,τW), i.e. it is nonzero and killed by rad End(W). Hence its image in Ext^1(W^K,τW^K) = K⊗Ext^1(W,τW) is nonzero and killed by rad End(W^K) = K⊗rad End(W). A sequence τW^K → E^K → W^K with nonzero class in this socle is almost split.

Let N be an indecomposable Λ^K-module not isomorphic to any X^K. There is a nonzero map g: P^K → N with P indecomposable projective over Λ. A map from some X^K to N is never a split monomorphism, so it factors through the source map of X^K, whose target is in add M^K. Iterating, g is a sum of composites that begin with r radical maps in add M^K, for every r. These vanish for large r, a contradiction. So the X^K are all the indecomposables.

Finally dim_K Hom(X^K,Y^K) = dim_k Hom(X,Y), so the two matrices agree. ∎

## Theorem 3. In the situation of Theorem 2, Λ is special biserial iff Λ^K is.

*Proof.* If (Q,I) satisfies Def. 3.1, so does (Q, K⊗I). Conversely let Λ^K be special biserial. Write e_i ∈ Λ for the vertex idempotents, R_i = e_iΛe_i, R_i^K = K⊗R_i, J = rad Λ. Complete sets of primitive orthogonal idempotents are conjugate, so after an inner automorphism Λ^K has a special biserial presentation with the same e_i. For an arrow β of Q write β' ∈ Λ^K for the corresponding arrow of that presentation. Q has no two parallel arrows, since Λ^K is representation-finite.

**(i) Let β: j→l be an arrow and w a nonzero path of length ≥ 2 from j to l in the arrows '. Then w ∈ rad(R_l^K)β' or w ∈ β' rad(R_j^K).** This is clear if w starts or ends with β'. Suppose it does neither, and let δ' ≠ β' be its first arrow. Let U be the sum of the non-uniserial indecomposable projective-injective modules. Then Λ^K/soc(U) is a string algebra (BHK Prop. 3.3(3)), and it is representation-finite. If w ≠ 0 there, then β' ≠ 0 there too (otherwise β' spans the simple socle of Λ^K e_j, which lies in Λ^Kδ', so β' = yδ' with y ∈ e_lΛ^K; as δ, β are not parallel, y ∈ rad and β' ∈ rad², impossible). The cyclic word β'^{-1}w then has all powers reduced and with no zero subpath, and it is not a proper power because it contains one inverse letter. So it is a band and the string algebra is representation-infinite, a contradiction. Hence w = 0 in Λ^K/soc(U), so w spans the simple socle of a non-uniserial projective-injective Λ^K e_j. This socle lies in Λ^Kβ' ≠ 0, so w = yβ' with y ∈ R_l^K, and y ∈ rad because w ∈ rad².

**(ii) Every element β ∈ e_l J^K e_j \ (J^K)² has the form uβ'v with units u ∈ R_l^K, v ∈ R_j^K.** Let N_m be the span of the paths of length ≥ m from j to l. By (i) and its proof, every path of length ≥ 2 from j to l either starts with β', or ends with β', or spans the line S = soc(Λ^K e_j), where Λ^K e_j is projective-injective; put S = 0 if the last case does not occur.

*Induction modulo S.* Modulo N_2, β is a nonzero multiple of β'. Suppose β ≡ uβ'v mod N_m + S with m ≥ 2, and let u_0, v_0 ∈ K^× be the scalar parts of the units u, v. Then β − uβ'v ≡ yβ' + β'x mod N_{m+1} + S, where y ∈ R_l^K and x ∈ R_j^K are combinations of paths of length ≥ m−1. So (u + v_0^{-1}y)β'(v + u_0^{-1}x) ≡ uβ'v + yβ' + β'x ≡ β mod N_{m+1} + S. As N_m = 0 for large m, we get β ∈ uβ'v + S for some units u, v.

*Correction in S.* If S ≠ 0, then S = Kw with w = yβ', y ∈ rad R_l^K, by (i), and β = uβ'v + cw with c ∈ K. Write v = v_0 + v_1 with v_1 ∈ rad R_j^K. Right multiplication by v_1 is a nilpotent endomorphism of Λ^K e_j, so it is not injective and kills the simple socle Kw. Hence yβ'v = v_0w + wv_1 = v_0w, and (u + c v_0^{-1}y)β'v = uβ'v + cw = β. This proves (ii).

**(iii) Choice of arrows over k.** For each arrow β: j→l choose β ∈ e_lJe_j \ J² (over k; possible since dim e_l(J/J²)e_j = 1). Let α: i→j and β: j→l be arrows with β'α' = 0. Write β = uβ'v, α = u'α'v' as in (ii) and vu' = μ + z_0, μ ∈ K, z_0 ∈ rad R_j^K. Then

βα = uβ'(vu')α'v' = uβ'z_0α'v' = β z α with z = v^{-1}z_0u'^{-1} ∈ rad R_j^K.

The set β rad(R_j) α is a k-subspace of Λ and βα ∈ K⊗(β rad(R_j) α), so βα = βzα for some z ∈ rad R_j, over k.

If β'cα' ≠ 0 for some path c of positive length from j to j, with first arrow γ', then γ'α' ≠ 0, so γ ≠ β, and β, γ are all the arrows starting at j. Hence for each α there is at most one β =: β_α with β'α' = 0 and β' rad(R_j^K) α' ≠ 0. For every other β with β'α' = 0 we get βsα = uβ'(vsu')α'v' = 0 for all s ∈ R_j. Choose z_α ∈ rad R_j with β_α α = β_α z_α α (z_α = 0 if there is no β_α) and put

α̂ = (1 − z_α)α.

Then β(1 − z_α)α = 0, and so β̂α̂ = (1 − z_β)β(1 − z_α)α = 0, **whenever β'α' = 0**. (This includes the case where α or β is a loop.)

Since α̂ ≡ α mod J², the elements e_i, α̂ define a surjection kQ → Λ with admissible kernel Î. Q satisfies Def. 3.1(1). If β̂α̂ ≠ 0 then β'α' ≠ 0, so Def. 3.1(2) for the presentation over K gives Def. 3.1(2) for (Q,Î). So Λ is special biserial. ∎

## Theorem 4 (Conjecture A over any field). For a representation-finite bound path algebra Λ over a field k of rank n: χ(Λ-mod) ≥ n, with equality iff Λ is special biserial.

*Proof.* Λ^K has rank n and, by Theorem 2, is representation-finite with χ(Λ^K-mod) = χ(Λ-mod). Enomoto's Theorem 6.8 gives χ(Λ^K-mod) ≥ n, with equality iff Λ^K is special biserial, which by Theorem 3 holds iff Λ is. (Enomoto uses right modules. The duality Hom_k(−,k) transposes the Hom matrix, and being special biserial is left-right symmetric.) ∎

## Checks

`check.py` (all checks pass) verifies: associativity and the change of arrows α̂ = (1−ρ)α in the example above over F_2, F_3, F_5; that for Dynkin types A, D, E the Euler form is 1 on roots and t² on t-multiples (the divisibility in Step 4); and that the magnitude from the Hom matrix is h−1 (BHK Theorem 4.3). These are sanity checks only; the proof does not depend on them.

## What the proof relies on, and what remains uncertain

* Enomoto, Theorem 6.8 (an arXiv preprint). The author's Lean 4 formalization is public (github.com/haruhisa-enomoto/magnitude-conjecture, commit 127bbee). Its statement file was read: it states the theorem for every finite-dimensional representation-finite algebra over an algebraically closed field, as used here. It was not built or replayed here.
* Iyama, §2.5 and Theorem 3.3, read in the arXiv version math/0307392. The Radical Layers Theorem is quoted there from *τ-categories I*, which was not opened, nor was Igusa–Todorov's paper.
* Gordon–Green's theorems on graded modules, quoted through Enomoto's Prop. 5.4; the original was not opened.
* Standard facts on string algebras: Λ/soc(U) is a string algebra, and a representation-finite string algebra has no bands (Butler–Ringel).
* Prior art: no treatment of the arbitrary-field case was found by web search. Zenodo, Semantic Scholar and the Palomar registry could not be opened, and part of the GitHub search was rate-limited.
* Lean: Conjecture A over arbitrary fields is **not** formally proved. `draft_v2.lean` compiles with one `sorry`, the main theorem. Proved in it, with the standard axioms only: the arithmetic `t = t²q ⇒ t = 1` ending Theorem 1; that replacing arrows α by (1 − z_α)α gives a presentation with the same quiver; and the final correction step of Theorem 3 (iii), taking its hypotheses (from (i), (ii) and descent of z to k) as assumptions. Missing: Theorems 1 and 2, parts (i) and (ii) of Theorem 3, and Enomoto's theorem. The import closure of Enomoto's formalization is 1,089 modules (about 284,000 lines, 11.9 MB) on Lean 4.33.1, so it could not be used in a single file on this Mathlib version.
* Second reading: the argument was reread step by step during the Lean work and no gap was found. The quotations of Iyama (§2.5, Theorem 3.3), Chen–Guo (Steps 1–2) and Enomoto (Prop. 5.4) were compared with those texts.

## References

1. E. D. Børve, D. Horiatakis, M. Kalck, arXiv:2607.07555.
2. H. Enomoto, arXiv:2610.00413.
3. O. Iyama, Trans. AMS 357 (2005) 709–734, arXiv:math/0307392.
4. L. Chen, Q. Guo, arXiv:2610.14638.
5. K. Igusa, G. Todorov, *Radical layers of representable functors*, J. Algebra 89 (1984) 105–147.
6. R. Gordon, E. L. Green, *Graded Artin algebras*, J. Algebra 76 (1982) 111–137.
7. M. C. R. Butler, C. M. Ringel, Comm. Algebra 15 (1987) 145–179.
8. A. Skowroński, J. Waschbüsch, J. Reine Angew. Math. 345 (1983) 172–181.
