# A characterization of the real Banach spaces with Šemrl's Properties B and C, and a counterexample to the C_0(L) criterion

**Source.** R. Wang, L. Tang, J. Luo, *Step-isometries on Banach spaces*, arXiv:2611.09463, Questions 5 and 6 (with the wording of Question 4); originally Problems 5.2 and 5.3 of P. Šemrl, J. Funct. Anal. 280 (2021) 108961 (the latter not opened, quoted through the former).

**Definitions.** X is a real Banach space, A ⊂ X dense. f : A → X is a *step-isometry* if ⌊‖x−y‖⌋ = ⌊‖f(x)−f(y)‖⌋ on A. X has *Property B* (*C*) if for every dense A every almost surjective step-isometry f : A → X (every step-isometry with dense image) extends to a surjective affine isometry of X. The questions ask to characterize these spaces.

**Verdict.**
1. Theorem 1: a necessary and sufficient condition, for every real Banach space (no separability). B and C are equivalent, and equivalent to "every bijective step-isometry X → X is an isometry".
2. The tempting criterion "X fails B iff X has a nonzero M-ideal isometric to some C_0(L)" is **false** in the direction ⇒ (Theorem 2). There are explicit spaces X_θ, 0<θ<1, isomorphic to c_0, with: X_θ fails B iff 1/θ is an integer; for 1/θ an integer there is no C_0(L) M-ideal.

"Characterize" is open-ended; whether this criterion is the kind of answer wanted is a matter of judgement. Question 4 (Property A) is not treated.

**Relation to the parallel folders routeB, routeC.** Folder routeB has a third proof (Gaussian vectors, Fourier uniqueness on X*), a sharper form of the criterion (a pair (W,d) with d locally constant), and independently the tree example in the case θ = 1/2; the dichotomy for general θ (Theorem 2) is only here. The agent of routeC found an equivalent theorem (with a weight m instead of the set Z; see the Remark in §1) and a different counterexample. Sections 2, 4 and 5 here were found independently and use a different argument. The short proof of periodicity (the inequalities with d = 1 in Lemma 3.1) was taken from there, re-proved here with slices; my own first proof was longer.

---

## 1. The theorem

E = E_X := weak*-closure of ext B_{X*}. It is weak*-compact, symmetric, and ‖x‖ = max_{φ∈E}|φ(x)|. Topology on E is always weak*. A function f : E → R is *homogeneous* if f(cφ) = c f(φ) whenever c ∈ R and φ, cφ ∈ E. Elements of X are continuous homogeneous functions on E.

**Theorem 1.** For a real Banach space X the following are equivalent:

1. X fails Property B;
2. X fails Property C;
3. there is a bijective step-isometry X → X that is not an isometry;
4. there is a nonempty set Z = −Z ⊂ X*∖{0}, contained in R·E, such that
   - (i) if ζ ∈ Z, φ ∈ E∖{0} and ζ ∈ Rφ, then ζ is an *integer* multiple of φ;
   - (ii) for each n = 1,2,3,…, the set {φ ∈ E : nφ ∈ Z} is relatively open in E;
   - (iii) every continuous homogeneous f : E → R that vanishes outside N_Z := {φ ∈ E∖{0} : Rφ ∩ Z ≠ ∅} is given by an element of X.

**Remark (weights).** Condition 4 is equivalent to: there are a nonempty relatively open N ⊂ E∖{0} and m : N → {1,2,…} such that (a) φ ∈ N, cφ ∈ E, c ≠ 0 imply cφ ∈ N and m(φ) = |c|m(cφ); (b) each φ ∈ N has a neighbourhood in N on which m(ψ) divides m(φ); (c) = (iii) for N. (From Z take m(φ) = gcd{n ≥ 1 : nφ ∈ Z}; from (N,m) take Z = {±kφ : φ ∈ N, k ≥ 1, m(φ) | k}.)

Standard facts used: [S] an almost surjective ε-nearisometry fixing 0 is within a finite distance of a surjective linear isometry (Theorem 2.2 of the paper; Omladič–Šemrl, Šemrl–Väisälä); [Ch] Choquet's lemma: weak*-open slices {ψ ∈ B_{X*} : ψ(u) > α} containing an extreme point φ of B_{X*} form a neighbourhood base at φ in B_{X*}; Krein–Milman and Milman; Hahn–Banach, Riesz, Tietze, Mazur–Ulam; Lusin separation of analytic sets.

(3)⇒(2): such a map (A = X) has dense image, and an affine isometry extending it would equal it. (2)⇒(1): dense image implies almost surjective.

## 2. (4) ⇒ (3)

**A function β.** Let ζ_0 ∈ Z. By Z ⊂ R·E and (i), ζ_0 = n_0φ_0 with φ_0 ∈ E, n_0 ≥ 1 (replace φ_0 by −φ_0 if needed). Let B_n = ∪_{0≤j≤n} jE, a weak*-compact symmetric set. B_n∖Z = ∪_{j≤n} j·(E∖{φ : jφ ∈ Z}) is compact by (ii) (for j = 0 it is {0}). Define β on B_{n_0} by Tietze: continuous into [0,1], β = 0 on B_{n_0}∖Z, β(±ζ_0) = 1. Given β on B_n, on the closed subset B_n ∪ (B_{n+1}∖Z) of B_{n+1} prescribe β and 0 respectively; these agree on the overlap, and Tietze extends to B_{n+1} with values in [0,1]. So β is defined on ∪B_n, 0 ≤ β ≤ 1, β = 0 off Z, β(ζ_0) = 1, and φ ↦ β(nφ) is continuous on E for each n. Replace β(ζ) by (β(ζ)+β(−ζ))/2, so β is even.

**The maps g_φ.** Let s : R → [0,1/16] be 1-periodic, s(t) = ¼min(t, ½−t) on [0,½], s = 0 on [½,1]. It is ¼-Lipschitz. For φ ∈ E, t ∈ R put

  k_φ(t) = sup_{n≥1} β(nφ)s(nt)/n, h_φ(t) = k_φ(t) − k_φ(−t), g_φ(t) = t + h_φ(t).

- Each term is ¼-Lipschitz and 1-periodic in t, so k_φ is, and h_φ is ½-Lipschitz and 1-periodic. Hence g_φ is an increasing homeomorphism of R, slopes in [½, 3/2], g_φ(t+1) = g_φ(t)+1. So for integers m ≥ 1: |a−b| < m ⇔ |g_φ(a)−g_φ(b)| < m.
- (φ,t) ↦ h_φ(t) is continuous on E×R: each term is, and the terms with index > n are ≤ 1/(16n).
- *Homogeneity:* h_{cφ}(ct) = c h_φ(t) if c ≠ 0 and φ, cφ ∈ E. Clear if φ = 0 (β(0) = 0). Let φ ≠ 0. If β(mcφ) ≠ 0 then ζ = mcφ ∈ Z, so by (i) mc is an integer, n := m|c| ≥ 1, and β(mcφ)s(mct)/m = |c|β(nφ)s(sgn(c)nt)/n. Conversely if β(nφ) ≠ 0 then nφ = (n/c)(cφ) ∈ Z, and by (i) n/c is an integer, so n arises from m = n/|c|. Hence k_{cφ}(ct) = |c|k_φ(sgn(c)t), and h_{cφ}(ct) = |c|(k_φ(sgn(c)t) − k_φ(−sgn(c)t)) = c h_φ(t).
- h_φ = 0 for φ ∈ E∖N_Z.
- For 0 < t ≤ 1/(4n_0): k_{φ_0}(t) ≥ s(n_0t)/n_0 = t/4, while s(−nt) ≠ 0 forces nt > ½, so k_{φ_0}(−t) ≤ sup_{n>1/(2t)} 1/(16n) ≤ t/8. So h_{φ_0}(t) ≥ t/8 > 0.

**The bijection.** For x ∈ X the function φ ↦ h_φ(φ(x)) is continuous and homogeneous on E and zero off N_Z. By (iii) it is an element of X; add x to get F(x) ∈ X with φ(F(x)) = g_φ(φ(x)) for all φ ∈ E. Likewise φ ↦ g_φ^{-1}(φ(y)) − φ(y) is continuous, homogeneous, and zero off N_Z, so each y equals F(x) for some x; F is injective since each g_φ is and E separates points. As ‖·‖ is a maximum over E, ‖x−y‖ < m ⇔ ‖F(x)−F(y)‖ < m for all integers m ≥ 1. So F is a bijective step-isometry, F(0) = 0. Were it an isometry, it would be linear (Mazur–Ulam), hence g_{φ_0} linear on φ_0(X) = R, and the bounded function h_{φ_0} would be 0, which is false. ∎

## 3. (1) ⇒ (4), part one: the functions g_φ

Let f : A → X be almost surjective and not extendable. By [S] (Lemma 2.3 of the paper), after a translation and a surjective linear isometry we have 0 ∈ A and a step-isometry F : A → X with F(0) = 0, ‖F(x)−x‖ ≤ M on A, F ≠ id.

**Lemma 3.1.** Let φ ∈ E, x, y ∈ A.
(a) φ(y)−φ(x) > d ⇒ φ(Fy)−φ(Fx) ≥ d, for d ∈ {0,1}. (b) φ(y)−φ(x) < 1 ⇒ φ(Fy)−φ(Fx) ≤ 1.

*Proof.* The hypotheses are weak*-open in φ and the conclusions weak*-closed, so we may assume φ ∈ ext B_{X*}. Let ε > 0. By [Ch] there are a unit vector u and α < 1 with φ in the slice S = {ψ ∈ B_{X*} : ψ(u) > α} and |(ψ−φ)(w)| < ε for ψ ∈ S, w ∈ {x,y,Fx,Fy}.
*Observation.* If v_k ∈ X, r_k → ∞, v_k/r_k → u, w ∈ X is fixed, and ψ_k is a norm-one functional with ψ_k(v_k−w) = ‖v_k−w‖, then ψ_k(u) → 1, so ψ_k ∈ S for large k.
Let c ∈ R and z_k ∈ A, ‖z_k−(k+c)u‖ < 1/k. For w ∈ {x,y} and large k,
 k+c−φ(w)−ε−1/k ≤ ‖z_k−w‖ ≤ k+c−φ(w)+ε+1/k:
the lower bound by testing with a norm-one ψ with ψ(u) = 1 (then ψ ∈ S), the upper by the Observation. Also F(z_k)/k → u.
(a) Take c with c−φ(x) > d and c−φ(y) < 0, and ε small. For large k, ‖z_k−x‖ > k+d and ‖z_k−y‖ < k. So ‖Fz_k−Fx‖ ≥ k+d, ‖Fz_k−Fy‖ < k. With ψ_k norming Fz_k−Fx: d < ‖Fz_k−Fx‖−‖Fz_k−Fy‖ ≤ ψ_k(Fy−Fx) ≤ φ(Fy−Fx)+2ε.
(b) Take c with c−φ(x) < 1, c−φ(y) > 0. For large k, ‖z_k−x‖ < k+1, ‖z_k−y‖ > k, so 1 > ‖Fz_k−Fx‖−‖Fz_k−Fy‖ ≥ ψ_k(Fy−Fx) ≥ φ(Fy−Fx)−2ε, with ψ_k norming Fz_k−Fy. Let ε → 0. ∎

For φ ∈ E∖{0}, φ(A) is dense in R. Put g^-_φ(t) = sup{φ(Fy) : y ∈ A, φ(y) < t}, g^+_φ(t) = inf{φ(Fy) : y ∈ A, φ(y) > t}. By (a) with d = 0 and ‖Fy−y‖ ≤ M:

(3.1) g^±_φ are nondecreasing, |g^±_φ(t)−t| ≤ M, g^-_φ(t) ≤ g^+_φ(t) ≤ g^-_φ(t') for t<t', and g^-_φ(φ(x)) ≤ φ(Fx) ≤ g^+_φ(φ(x)) for x ∈ A.

So g^-_φ = g^+_φ except at countably many *jumps*. Let h_φ(t) = g^-_φ(t)−t. By (a), (b) with d = 1:

(3.2) h_φ(t+1) = h_φ(t) for all but countably many t.

(3.3) As a sup of functions with open superlevel sets, (φ,t) ↦ g^-_φ(t) is lower semicontinuous on (E∖{0})×R, and g^+ is upper semicontinuous. Hence both are Borel, and both are continuous at each (φ,t) where t is not a jump of φ. If t is not a jump of φ, x_i ∈ A and φ(x_i) → t, then φ(Fx_i) → g^-_φ(t).

(3.4) If φ, cφ ∈ E∖{0}, then g^-_{cφ}(ct) = c g^-_φ(t) when c>0, and = c g^+_φ(t) when c<0. So t is a jump of φ iff ct is a jump of cφ, and h_{cφ}(ct) = c h_φ(t) at non-jumps.

Let N = {φ ∈ E : φ(Fx) ≠ φ(x) for some x ∈ A}. N is open, 0 ∉ N, N is stable under φ ↦ cφ ∈ E (c ≠ 0), and N ≠ ∅ because F ≠ id and E is norming.

(3.5) For φ ∈ E∖{0}: φ ∈ N iff h_φ is not a.e. constant. If h_φ = b a.e., then by monotonicity g^±_φ(t) = t+b for all t, so φ(Fx) = φ(x)+b on A; x = 0 gives b = 0, so φ ∉ N. If φ ∉ N, clearly g^±_φ(t) = t.

**Definition of Z.** For φ ∈ E∖{0} and n ≥ 1 let a_n(φ) = ∫_0^1 h_φ(t)e^{−2πint}dt. It is continuous on E∖{0}: if φ_i → φ (net), then g^-_{φ_i}(t) → g^-_φ(t) at non-jumps t of φ, and monotone uniformly bounded functions converging on a dense set of points, sandwiched on fine finite partitions, converge in L¹[0,1]. Let
 Z = {±nφ : φ ∈ E∖{0}, n ≥ 1, a_n(φ) ≠ 0}.

*Claim.* If φ, cφ ∈ E∖{0}, n ≥ 1, a_n(φ) ≠ 0, then n/|c| is an integer and a_{n/|c|}(cφ) ≠ 0. Indeed h_{cφ}(t) = c h_φ(t/c) a.e. is 1-periodic a.e., so h_φ is 1/c-periodic a.e.; as its n-th Fourier coefficient is nonzero, e^{2πin/c} = 1. And a_{n/|c|}(cφ) is the mean over R of c h_φ(t/c)e^{−2πi(n/|c|)t}, i.e. c a_n(φ) or c·conj a_n(φ).

By the claim, Z satisfies (i): if ζ = ±nφ ∈ Z as in the definition and ψ = cφ ∈ E, then ζ = ±(n/c)ψ. Moreover for φ ∈ E, n ≥ 1: nφ ∈ Z ⇔ φ ≠ 0 and a_n(φ) ≠ 0. (⇐ is clear. If nφ = ±n'φ' with a_{n'}(φ') ≠ 0, then φ = cφ' with |c| = n'/n, and the claim gives a_n(φ) ≠ 0.) So (ii) holds by continuity of a_n. By (3.5) and (3.2), φ ∈ N iff some a_n(φ) ≠ 0, n ≥ 1 (h_φ is real). Hence N_Z = N, and Z ≠ ∅.

It remains to prove (iii) for N.

## 4. (1) ⇒ (4), part two: condition (iii)

X embeds isometrically in C(E) as a closed subspace. By Hahn–Banach and Riesz, (iii) follows from:

**Proposition 4.1.** Let μ be a finite signed Radon measure on E with ∫φ(x)dμ(φ) = 0 for all x ∈ X, and f : E → R continuous, homogeneous, zero off N. Then ∫f dμ = 0.

*Idea.* Fx ∈ X for x ∈ A, so ∫(φ(Fx)−φ(x))dμ(φ) = 0: a "sum" of ridge functions h_φ∘φ vanishes. The Fourier transform of a ridge function lives on the line Rφ, so the contributions of different lines vanish separately.

**4.1. Reduction to the separable case.** There is a countable S ⊂ X such that
 (α) if ψ,ψ' ∈ E, c ∈ [−1,1], ψ' = cψ on S, then f(ψ') = cf(ψ);
 (β) if f(ψ) ≠ 0 then ψ(Fx) ≠ ψ(x) for some x ∈ A∩S.
For (α): {(ψ,ψ',c) ∈ E×E×[−1,1] : |f(ψ')−cf(ψ)| ≥ 1/n} is compact and, f being homogeneous (and f(0) = 0 if 0 ∈ E), disjoint from ∩_{x∈X}{ψ'(x) = cψ(x)}; so finitely many x suffice for each n. For (β): the compact set {|f| ≥ 1/n} is covered by the open sets {ψ : ψ(Fx) ≠ ψ(x)}, x ∈ A.
By a standard closing-off argument there are a closed separable subspace X_0 ⊃ S and a countable D ⊂ A∩X_0, dense in X_0, with 0 ∈ D, A∩S ⊂ D, F(D) ⊂ X_0.
Let r : E → X_0* be restriction, E_0 = r(E), a weak*-compact metrizable symmetric subset of B_{X_0*}. By (α) (c = 1) f = f_0∘r with f_0 : E_0 → R, continuous since r is a quotient map onto E_0. By (α), f_0 is homogeneous on E_0 (if η' = cη with |c|>1 exchange the roles). Let ν = r_*μ. Then ν annihilates X_0 and ∫f dμ = ∫f_0 dν.
The elements of E_0 satisfy the conclusion (a) of Lemma 3.1 for F|_D : D → X_0. So g^±_η, h_η are defined for η ∈ E_0∖{0} (with D for A), and (3.1), (3.3), (3.4) hold. By (β) and the argument of (3.5) (which only uses 0 ∈ D):

(4.1) if η ∈ E_0 and f_0(η) ≠ 0, then η ≠ 0 and h_η is not a.e. constant.

(If X_0 = {0} then f = 0.) Write E_0' = E_0∖{0}.

**4.2. Random points.** Let v_1,v_2,… be linearly independent unit vectors with dense span in X_0 (a finite list if dim X_0 < ∞; then the arguments below stop at n = dim X_0). Let t_1,t_2,… be independent standard Gaussians and ξ = Σ2^{−j}t_jv_j, convergent a.s. For η ∈ E_0', η(ξ) is a centred Gaussian of positive variance, so a.s. not a jump of η. By Fubini, a.s. for |ν|-a.e. η ∈ E_0' the number η(ξ) is not a jump of η. For such ξ choose x_i ∈ D, x_i → ξ. By (3.3) η(Fx_i−x_i) → h_η(η(ξ)) for |ν|-a.e. η ∈ E_0', boundedly by M, and ∫η(Fx_i−x_i)dν = 0. So a.s.

(4.2) ∫_{E_0'} h_η(η(ξ)) dν(η) = 0.

**4.3. Separation of lines.** Let W_n = span(v_1,…,v_n), P_n the projective space of W_n*, and for bounded Borel χ on P_n put
 Φ_χ(ξ) = ∫_{η|W_n ≠ 0} χ([η|W_n]) h_η(η(ξ)) dν(η).

*Claim 1.* Write ξ = w+y with w ∈ W_n the part from t_1,…,t_n. For a.e. y, w ↦ Φ_χ(w+y) is a.e. constant on W_n.
*Proof.* The class of such χ is closed under bounded pointwise limits of sequences, so let χ be smooth; regard it as an even, 0-homogeneous smooth function on W_n*∖{0}. By (4.2) and Fubini, for a.e. y the left side of (4.2) at ξ = w+y vanishes for Lebesgue-a.e. w. Its part over η with η|W_n = 0 is a number b independent of w. Let θ ∈ S(W_n) with θ̂ ∈ C_c^∞(W_n*∖{0}), and let θ_χ ∈ S(W_n) have Fourier transform χθ̂. For ω ∈ W_n*∖{0} let R_ωθ(σ) be the integral of θ over {ω = σ}, normalized so that ∫_{W_n} q(ω(w))θ(w)dw = ∫q R_ωθ dσ for bounded Borel q. The Fourier transform of R_ωθ is τ ↦ θ̂(τω), and χ(τω) = χ(ω) for τ ≠ 0, so R_ωθ_χ = χ(ω)R_ωθ. Applying this with q(σ) = h_η(σ+η(y)), ω = η|W_n, and Fubini,
 ∫Φ_χ(w+y)θ(w)dw = ∫_{η|W_n≠0}∫h_η(η(w+y))θ_χ(w)dw dν(η) = −b∫θ_χ = −bθ̂_χ(0) = 0.
So the bounded function w ↦ Φ_χ(w+y) has Fourier transform supported in {0}: it is a bounded polynomial, i.e. constant a.e. ∎

*Claim 2.* Φ_χ(ξ) is a.s. constant. *Proof.* For n' ≥ n, Φ_χ is also of the form in Claim 1 for W_{n'} (with the bounded Borel function on P_{n'} equal to χ([ω|W_n]) if ω|W_n ≠ 0 and 0 otherwise). So Φ_χ(ξ) is a.s. a function of (t_j)_{j>n'} for each n', hence independent of (t_1,…,t_{n'}) and E[Φ_χ | t_1,…,t_{n'}] = EΦ_χ. Let n' → ∞. ∎

Let 𝓛 be the σ-algebra on E_0' generated by the sets {η : η|W_n ≠ 0, [η|W_n] ∈ β}, n ≥ 1, β ⊂ P_n Borel. These sets form a π-system (increasing in n), and E_0' is the increasing union of {η|W_n ≠ 0}. By Claim 2 and the monotone class theorem:

(4.3) for each bounded 𝓛-measurable χ, ∫_{E_0'} χ(η)h_η(η(ξ))dν(η) is a.s. constant.

Let s(η) = η(v_j) for the first j with η(v_j) ≠ 0 (η ∈ E_0'). s is Borel, nowhere 0, |s| ≤ 1, and s(cη) = cs(η). Let π(η) = (η(v_j)/s(η))_j ∈ R^ℕ. The fibres of π are the sets Rη∩E_0', and π is 𝓛-measurable.

(4.4) A Borel function on E_0' that is constant on the sets Rη∩E_0' is 𝓛-measurable. For if B ⊂ E_0' is Borel and saturated, π(B) and π(E_0'∖B) are disjoint analytic sets; a Borel set G separating them has B = π^{−1}(G). The same holds with a Borel parameter (use π×id).

**4.4. End of the proof.** Let ξ' be an independent copy of ξ and Δ(η) = h_η(η(ξ))−h_η(η(ξ')). 𝓛 is countably generated (being σ(π)), so by (4.3), a.s. ∫_BΔdν = 0 for all B ∈ 𝓛 simultaneously. Let λ(B) = ∫_B s dν for B ∈ 𝓛, a finite signed measure on 𝓛. Let G be the set of η ∈ E_0' for which neither η(ξ) nor η(ξ') is a jump; G is Borel, saturated by (3.4), and a.s. |ν|-conull. On G, Δ/s is constant on lines by (3.4), so 𝓛-measurable by (4.4), and ∫_{B∩G}(Δ/s)dλ = ∫_{B∩G}Δdν = 0 for B ∈ 𝓛. So a.s. Δ(η) = 0 for |λ|-a.e. η. By Fubini, for |λ|-a.e. η, h_η(η(ξ)) = h_η(η(ξ')) a.s., so h_η(η(ξ)) is a.s. constant; as η(ξ) has a positive density, h_η is a.e. constant, and f_0(η) = 0 by (4.1). Finally f_0/s is 𝓛-measurable by (4.4) and |λ|-integrable (|λ| ≤ |s||ν| on 𝓛), so
 ∫f_0dν = ∫_{E_0'}(f_0/s)dλ = 0. ∎

This proves Proposition 4.1 and Theorem 1. ∎

## 5. The spaces X_θ

Let 𝒯 = ∪_{k≥0} ℕ^k be the tree of finite sequences of natural numbers, |s| the length of s, s^- its predecessor (s ≠ ∅). For 0<θ<1 let X_θ be the space of f : 𝒯 → R such that Tf ∈ c_0(𝒯), where Tf(∅) = f(∅), Tf(s) = f(s)−θf(s^-), with the supremum norm.

T is an isomorphism onto c_0(𝒯): ‖Tf‖ ≤ (1+θ)‖f‖, and f(s) = Σ_{j=0}^{|s|}θ^j(Tf)(s^{(j)}) (s^{(j)} the j-th predecessor) gives ‖f‖ ≤ ‖Tf‖/(1−θ). So X_θ is a separable Banach space isomorphic to c_0. For fixed s, f(s⌢m) → θf(s) as m → ∞.

**Theorem 2.** (a) If 1/θ is an integer, X_θ fails Properties B and C.
(b) If 1/θ is not an integer, X_θ has Properties B and C.
(c) X_θ has no nonzero M-ideal isometric to a space C_0(L), L locally compact Hausdorff.

**Proof of (a), independent of Theorem 1.** Let q = 1/θ ≥ 2, let g : R → R, g(t) = ⌊t⌋+(u+u²)/2 with u = t−⌊t⌋. g is an increasing bijection with g(t+1) = g(t)+1, and g, g^{−1} are Lipschitz with constants 3/2, 2. Put g_k(t) = q^{−k}g(q^kt). Then g_k(t+1) = g_k(t)+1 because q^k is an integer, so |a−b| < m ⇔ |g_k(a)−g_k(b)| < m for integers m ≥ 1, and hence ⌊|a−b|⌋ = ⌊|g_k(a)−g_k(b)|⌋. The Lipschitz constants are unchanged, and g_{k+1}(t/q) = g_k(t)/q. Define
 F(f)(s) = g_{|s|}(f(s)).
Since |F(f)(s)−θF(f)(s^-)| = |g_{|s|}(f(s))−g_{|s|}(θf(s^-))| ≤ (3/2)|f(s)−θf(s^-)|, F maps X_θ into itself; the same argument for g_k^{−1} shows that F is a bijection. It remains to compare norms of differences, which are suprema over 𝒯. If ‖f−f'‖ < m then ‖F(f)−F(f')‖ ≤ m, and strictness is needed. The supremum for d = f−f' is attained: if |d(s_k)| → ‖d‖ > 0 with distinct s_k, then Td(s_k) → 0 gives limsup|d(s_k)| ≤ θ‖d‖ < ‖d‖, a contradiction. This applies to F(f)−F(f') ∈ X_θ too. So ‖f−f'‖ < m ⇔ ‖F(f)−F(f')‖ < m, and F is a bijective step-isometry. It is not an isometry: for f(s) = θ^{|s|}/2 (Tf is supported at ∅), F(f)(s) = q^{−|s|}g(1/2) = (3/8)θ^{|s|}, so ‖f−0‖ = 1/2 but ‖F(f)−F(0)‖ = 3/8. Taking A = X_θ, X_θ fails C and B. ∎

**The set E for X_θ.** Let e_s(f) = f(s). Then E = {±θ^je_s : s ∈ 𝒯, j ≥ 0} ∪ {0}, all these points being distinct. *Proof.* The set {±e_s} is norming, so ext B_{X*} is in its weak*-closure. Let s_k be distinct. Passing to a subsequence, for each j the j-th predecessors s_k^{(j)} are eventually constant, or eventually undefined, or pairwise distinct. In f(s_k) = Σ_jθ^j(Tf)(s_k^{(j)}) let k → ∞ (dominated convergence): if j_0 is the least j for which s_k^{(j)} is eventually constant, = t, then j_0 ≥ 1 and e_{s_k} → θ^{j_0}e_t; if there is none, e_{s_k} → 0. Conversely θ^je_s = lim_m e_{s⌢(m,…,m)} (j entries m), and letting j → ∞ gives 0. So the weak*-closure of {±e_s} is the stated set E'. Let u_s = T^{−1}(1_{s}), i.e. u_s(t) = θ^{|t|−|s|} if t extends s, and 0 otherwise. On E', |φ(u_s)| ≤ 1 with φ(u_s) = 1 only for φ = e_s. By Krein–Milman and Milman, the face {φ ∈ B_{X*} : φ(u_s) = 1} has its extreme points in E', so it is {e_s}, and e_s is extreme. So E = E'. Applying θ^je_s to the functions u_t shows the points are distinct, and that Re_s∩E = {±θ^je_s : j ≥ 0}∪{0}. ∎

**Proof of (b).** Suppose X_θ fails B. Take Z from Theorem 1, ζ ∈ Z. ζ lies on some line Re_s, so by (i) for φ = θ^je_s, ζ = n_jθ^je_s with integers n_j ≠ 0, for all j ≥ 0. So n_0(1/θ)^j ∈ ℤ for all j. Then 1/θ is rational, = p/q' in lowest terms, and q'^j divides n_0 for all j; so q' = 1 and 1/θ is an integer. ∎

**Proof of (c).** Let J ≠ 0 be an M-ideal isometric to C_0(L). Then X* = J*⊕_1J^⊥ and ext B_{X*} = ext B_{J*}∪ext B_{J^⊥}, and restriction to J sends ext B_{X*} into ext B_{J*}∪{0} = {±δ_l : l ∈ L}∪{0} =: Q. Q is weak*-closed in C_0(L)*. Since J ≠ 0, e_s|_J ≠ 0 for some s, so e_s|_J = ±δ_l. But e_{s⌢m} → θe_s, so θe_s|_J = ±θδ_l ∈ Q, which is false as 0<θ<1. ∎

**Consequence.** All X_θ are isomorphic, and for each of them E carries *all* continuous homogeneous functions as elements of X_θ (if f is such a function, f(e_s)−θf(e_{s^-}) → 0, by the limits computed above), so condition (iii) holds with N_Z = E∖{0}. The difference between X_{1/2} (no B) and X_{2/3} (B) is purely the integrality condition (i). So neither the presence of C_0(L) M-ideals nor condition (iii) alone decides Property B.

## 6. The C_0(L) criterion: what is true

**Corollary 3.** (a) If X has a nonzero M-ideal J isometric to C_0(L), then X fails B and C.
(b) If every element of E∖{0} has norm 1 (for instance if ext B_{X*} or ext B_{X*}∪{0} is weak*-closed), the converse holds.

*Proof.* (a) Let N = E∖J^⊥, open in E. As in 5(c), if φ ∈ N then φ|_J = ±δ_l; as ‖φ‖ ≤ 1 and X* = J*⊕_1J^⊥, φ is the unique norm-one extension ±δ̂_l. So N = {±δ̂_l}, all of norm 1. Take Z = N: (i) holds, since E∩Rφ∖{0} = {±φ} for φ ∈ N; (ii) for n = 1 the set is N, for n ≥ 2 it is empty. (iii): let f be as there. Restriction to J is a homeomorphism from N onto {±δ_l} (if δ̂_{l_i}|_J → δ_l, every cluster point of δ̂_{l_i} is a norm-one extension of δ_l), and the sets {|f| ≥ ε} are compact in N. So l ↦ f(δ̂_l) is in C_0(L) = J, and the corresponding x ∈ J agrees with f on N, and vanishes on E∩J^⊥ = E∖N.
(b) Let X fail B and take Z from Theorem 1. Then N_Z = ∪_n{φ ∈ E : nφ ∈ Z} is open in E by (i), (ii) and symmetry. Choose φ_0 ∈ N_Z and z ∈ X with φ_0(z) > 0, let L = {φ ∈ N_Z : φ(z) > 0} (locally compact, L∩−L = ∅) and J = {x ∈ X : x = 0 on E∖(L∪−L)}. By hypothesis lines meet E∖{0} in pairs ±φ or not at all, so each function in C_0(L), extended oddly to −L and by 0 elsewhere, is continuous and homogeneous on E, and by (iii) is in X. So J ≅ C_0(L), isometrically. J is an M-ideal by the 3-ball property (Alfsen–Effros; Harmand–Werner–Werner, Thm I.2.2): for y_1,y_2,y_3 ∈ B_J, x ∈ B_X put e = max|y_i| and y = max(−e, min(e, x)) on E. y is continuous, homogeneous and 0 off L∪−L, so y ∈ J. Where |x| ≤ e, |x+y_i−y| = |y_i| ≤ 1; elsewhere |x+y_i−y| ≤ (|x|−e)+e ≤ 1. ∎

## 7. Checks, and what remains uncertain

- `check_tree.py` (exact rational arithmetic) tests the step property, the compatibility g_{k+1}(t/q) = g_k(t)/q, the map F of 5(a) on finite trees, and the homogeneity, periodicity and slope bounds of the h_φ of Section 2 on random lines. No failure. This tests the easy direction only.
- The proof of (1) ⇒ (4) was checked by hand, line by line, not by machine. `draft.lean` contains the formal statement only.
- The parallel folders routeB and routeC have further proofs of equivalent theorems, by different Fourier arguments.
- Prior art: web searches and our tracker and GitHub lookup found no characterization beyond the reflexive case (Theorem 5.12 of the paper). Zenodo, the Palomar registry and citation indexes could not be opened, nor was Šemrl's article.

## References

- R. Wang, L. Tang, J. Luo, *Step-isometries on Banach spaces*, arXiv:2611.09463.
- P. Šemrl, J. Funct. Anal. 280 (2021) 108961 (not opened).
- J. Balogh, M. Walters, A. Zsák, *Random geometric graphs in reflexive Banach spaces*, arXiv:2409.04237 (cited through the first paper).
- P. Šemrl, J. Väisälä, *Nonsurjective nearisometries of Banach spaces*, arXiv:math/0112294 (cited through the first paper).
- P. Harmand, D. Werner, W. Werner, *M-ideals in Banach spaces and Banach algebras*, LNM 1547 (from memory).
