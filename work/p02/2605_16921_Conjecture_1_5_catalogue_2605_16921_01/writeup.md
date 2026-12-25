# Conjecture 1.5 of arXiv:2605.16921 is false for every d >= 2

**Source.** M. Fraczyk, S. Machado, *ASL_n(Z) invariant random subsets of Z^n*, arXiv:2605.16921v1, Section 1.3.

**Conjecture 1.5 (verbatim).** Let Λ be an ASL_d(R)-invariant point process. Then, either Λ is a Poisson point process, or there exists an ASL_d(R)-invariant random cut-and-project set S and an ASL_d(R)-invariant coupling (Λ, S), such that Λ ∩ S ≠ ∅ almost surely.

**Conventions of the paper.** A point process is a random element of M(R^d), the locally finite sums of Dirac masses. A cut-and-project set is Λ(L,W) = π(L ∩ (R^d × W)), where L is a translate of a lattice in R^m = R^d ⊕ R^{m-d}, W ⊂ R^{m-d} is compact of positive measure, and π is the projection to R^d. ASL_d(R) acts on R^m preserving the decomposition and in the standard way on R^d; L is random with invariant law.

**Verdict.** Disproved for all d ≥ 2, by a simple, infinite, translation-mixing process. The same process disproves Conjecture 1.6. The argument uses two classical theorems (Howe–Moore and Siegel's mean value theorem). There is no complete Lean proof yet.

Quicker counterexamples to the literal wording exist, but they are not what the authors mean: the empty process; a Poisson process with every multiplicity doubled (M(R^d) allows multiplicities; by Theorem B it meets no S); a mixture of two Poisson processes of different intensity. The process below is none of these.

## The process

Let n = d+1 ≥ 3, G = SL_n(R), X = the space of unimodular lattices L ⊂ R^n = R^d × R, with its G-invariant probability measure. For L ∈ X put

  Λ(L) = { x/h : (x,h) ∈ L, 1 ≤ h ≤ 3 } ⊂ R^d   (as a set, without multiplicities).

**Theorem A.** Λ is an ASL_d(R)-invariant simple point process with locally finite intensity. It is mixing (so ergodic) under translations, almost surely infinite, and not Poisson.

*Local finiteness, intensity.* If A ⊂ R^d is bounded and Borel, points of Λ ∩ A come from vectors of L in the bounded set C_A = {(x,h) : 1≤h≤3, x/h ∈ A}, which omits 0. So Λ∩A is finite, and by Siegel's mean value theorem E#(Λ∩A) ≤ vol(C_A) = |A|·∫_1^3 h^d dh < ∞.

*Invariance.* For g ∈ SL_d(R), v ∈ R^d let T_{g,v}(x,h) = (gx + hv, h). This is an element of G, (g,v) ↦ T_{g,v} is a homomorphism of ASL_d(R) into G, h is unchanged, and (gx+hv)/h = g(x/h)+v. So Λ(T_{g,v}L) = gΛ(L)+v, and the law of Λ is invariant.

*Mixing.* The translations correspond to the closed noncompact subgroup U = {T_{1,v}} ≅ R^d of the simple group G, which has finite centre. By Howe–Moore U is mixing on X, hence on the factor Λ.

*Infinite.* By Siegel's theorem the expected number of vectors of L in C_A is positive if |A|>0. So Λ ≠ ∅ with positive probability, hence almost surely by ergodicity. A nonempty finite random set cannot be translation-invariant in law (its barycentre would have a translation-invariant probability law on R^d). So Λ is a.s. infinite.

*Not Poisson.* Take 2^n+1 distinct points of Λ(L) and for each one a vector (x_i,h_i) ∈ L. Two of these vectors are congruent modulo 2L, so (z,l) = ½((x,h)+(y,k)) ∈ L, and l = (h+k)/2 ∈ [1,3]. Then
  z/l = (h/(h+k))·(x/h) + (k/(h+k))·(y/k) ∈ Λ(L),
which is strictly between the distinct points x/h and y/k. So Λ(L) contains three distinct collinear points whenever it has more than 2^n points. A Poisson process of intensity η>0 on R^d, d ≥ 2, is a.s. infinite and a.s. has no three distinct collinear points. The same argument shows that Λ is not a mixture of Poisson processes. ∎

## No invariant coupling with a cut-and-project set meets Λ

**Theorem B.** Let d ≥ 2. Let Λ be any ASL_d(R)-invariant simple point process with locally finite intensity which is ergodic under translations. Let (Λ,S) be a coupling, invariant under the diagonal action of translations, with a random locally finite set S such that S−S is a.s. locally finite. Then Λ∩S = ∅ almost surely.

*Cut-and-project sets qualify.* If S = Λ(L,W), L = L_0+t with L_0 a lattice, then S−S ⊂ π(L_0 ∩ (R^d × (W−W))), and W−W is compact, so S−S is locally finite. Nothing else about S is used: not the regularity of W, not how ASL_d(R) acts on R^{m-d}, not the dimension m, which may even be random. ASL_d(R)-invariance of S and of the coupling refers to the standard action on R^d, so translations act by S ↦ S+v.

**Step 1. For every fixed δ ≠ 0, a.s. no two points of Λ differ by δ.** Let ν_δ(A) = E#{p ∈ Λ∩A : p−δ ∈ Λ}. This is a translation-invariant measure bounded by the intensity of Λ, so ν_δ = c(δ)·Leb with c(δ)<∞. For g ∈ SL_d(R), replacing Λ by gΛ gives ν_{gδ}(gA) = ν_δ(A), so c(gδ) = c(δ). As d ≥ 2, SL_d(R) is transitive on R^d∖{0}, so c(δ)=c is constant. Let Q be the unit cube, Q' the ball of radius 1 around Q, N_δ = #{p ∈ Λ∩Q : p−δ ∈ Λ}, and let δ_1, δ_2, … be distinct nonzero vectors of length ≤ 1. For K>0,
  c = E N_{δ_i} ≤ E[N_{δ_i}; #(Λ∩Q') ≤ K] + E[#(Λ∩Q); #(Λ∩Q') > K].
On {#(Λ∩Q') ≤ K} the sum Σ_i N_{δ_i} is at most the number of ordered pairs in Λ∩Q', so at most K². Hence the first term tends to 0 as i → ∞ for fixed K. The second tends to 0 as K → ∞, by dominated convergence. So c = 0.

**Step 2. D = S−S is independent of Λ.** Let B_1, B_2, … be the balls with rational centre and radius, and J = (1[D∩B_j ≠ ∅])_j ∈ {0,1}^N. D is closed, so J determines D: u ∈ D iff D∩B_j ≠ ∅ for all B_j ∋ u. J is unchanged when S is translated. For measurable A ⊂ {0,1}^N the measure μ_A = P(Λ ∈ ·, J ∈ A) is therefore translation-invariant, and μ_A ≤ μ, the law of Λ. Its density with respect to μ is translation-invariant, hence constant by ergodicity. So μ_A = P(J∈A)·μ, which is independence.

**Step 3.** For a fixed countable set D, Step 1 shows that a.s. no two distinct points of Λ differ by an element of D. By Step 2 and Fubini this holds a.s. for the random D = S−S. If p ≠ q were both in Λ∩S, then p−q ∈ D∖{0}, which is excluded. So #(Λ∩S) ≤ 1 almost surely.

**Step 4.** Λ∩S is equivariant, so its law is translation-invariant. If it were a single point with positive probability, the law of this point would be a nonzero finite translation-invariant measure on R^d, which does not exist. So Λ∩S = ∅ a.s. ∎

**Conclusion.** The process of Theorem A satisfies the hypotheses of Theorem B. It is not Poisson, and for every invariant random cut-and-project set S and every invariant coupling, Λ∩S = ∅ almost surely, instead of being nonempty almost surely. This contradicts Conjecture 1.5 for each d ≥ 2. ∎

**Conjecture 1.6** says that an ASL_d(R)-invariant process whose R^d-action is weakly mixing is Poisson. Mixing implies weak mixing, so Theorem A contradicts it for each d ≥ 2.

**Remark (d = 1).** ASL_1(R) consists of translations only, and the paper calls that situation unclassifiable, so this case is not the point of the conjecture. It fails there too: delete from a Poisson process on R all points having another point within distance 1. The result is ergodic, not Poisson, and has no two points at a given distance δ≠0 a.s. Steps 2–4 then apply.

**Remark (where the example sits).** Λ is a projective analogue of a cut-and-project set: the slab R^d×[1,3] is a window, but translations act by the shear (x,h) ↦ (x+hv,h) instead of (x,h) ↦ (x+v,h). The shear is not a product action on R^d ⊕ R, so it is not covered by the definition in the paper.

## Checks

`check.py` (exact rational arithmetic, d = 2, 40 random lattices) tests the equivariance on finite pieces and the collinear-triple property; every assertion passed (9454 triples). It is a sanity check and no part of the proof.

## Lean

`draft.lean` contains the definitions, the statement, the proved lemma `slab_between` (the collinear triple) and the final theorem with `sorry`. It is not an accepted proof. The Lean statement is for d ≥ 2 and for simple, a.s. nonempty processes, so the trivial counterexamples do not decide it.
Plan for a complete proof with d = 2, avoiding Haar measure on SL_3(R):
1. Use Lebesgue measure on 3×3 real matrices with 0 < det ≤ 1; it is invariant under SL_3(R) on the left and SL_3(Z) on the right. Reduction theory gives a set R of finite measure meeting every right orbit; weighting R by the inverse of the number of returns gives a finite SL_3(R)-invariant measure on lattices. The covolume is then random, which is harmless.
2. Finite intensity: Siegel's bound, or a direct estimate on R.
3. Mautner's lemma: an L² function invariant under U is invariant under SL_2(R). This replaces ergodicity: the density in Step 2 is then SL_2-invariant, so Step 1 applies to each μ_A.
4. Steps 1–4 above, and the collinearity argument with a.s. non-collinearity for Poisson processes.

## What remains uncertain

- Prior art: arXiv full text and web search extracts showed no solution. The GitHub issue search was rate limited, and Zenodo, Palomar and Semantic Scholar are blocked on this machine, so these were not searched. Open Math Agents PR 248115 is reported by a public tracker as disproving a Lean version with an empty configuration for d = 1 ("outcome misstated"); we did not open it.
- The argument has not been refereed or formally verified.

## References

- M. Fraczyk, S. Machado, arXiv:2605.16921 (introduction read).
- R. Rühr, Y. Smilansky, B. Weiss, *Classification and statistics of cut-and-project sets*, arXiv:2012.13299 (definitions looked up in the text).
- R. Howe, C. Moore, *Asymptotic properties of unitary representations*, J. Funct. Anal. 32 (1979) (standard result, cited from memory).
- C. L. Siegel, *A mean value theorem in geometry of numbers*, Ann. of Math. 46 (1945) (standard result, cited from memory).
