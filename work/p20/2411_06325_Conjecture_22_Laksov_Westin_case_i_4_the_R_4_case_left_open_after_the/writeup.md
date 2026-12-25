# Laksov–Westin Conjecture 22, case R_4 (arXiv:2411.06325): disproved

## Source
R. Ludhani, *Projective Nullstellensatz for not necessarily algebraically closed fields*, arXiv:2411.06325v2, Section 4. Ludhani gives the conjecture as Conjecture 22 (from Laksov–Westin, LNM 1420, 1990, Section 8). He refutes the cases R_1, R_2 and R_3 and leaves R_4 open: "We are uncertain whether the above counterexample for R1, R2 and R3 could also work for R4".
I read the arXiv text. I could not read the 1990 original by Laksov and Westin.

## Statement (as in the paper)
R_4 is the set of polynomials p(y_0,...,y_m) over k that satisfy two conditions:
- p has only the trivial zero (in K^{m+1});
- p is quasi-homogeneous in consecutive blocks of variables {y_0..y_{m_1}}, ..., {y_{m_{i-1}+1}..y_{m_i}}, with weights w_1 < ... < w_i.

For an ideal I of R = k[X_1..X_n], set R_4(I) = { f : there are p in R_4 and f_1..f_m with p(f,f_1,..,f_m) in I }.
Conjecture: for all fields k ⊆ K and all ideals I, R_4(I) = I(Z_K(I)).

**Convention.** I take the weights to be positive integers, which is the standard meaning of "quasi-homogeneous". The paper also notes R_1 ⊆ R_2 ⊆ R_3 ⊆ R_4, which is consistent with this reading.
- The proof also works for weights that are nonzero integers of either sign (see Remark 1).
- If a weight of 0 were allowed, R_4 would be the set of all anisotropic polynomials. That reading is degenerate, and for it the test case below is **not** a counterexample (see Remark 2).

The brief claimed that "weight 0 would give all of Laksov's P_K(m)". This is inaccurate: P_K(m) consists of homogeneous p with Z_K(p) ⊆ Z_K(y_0), and these are in general not anisotropic.

## Verdict: false. Counterexample: k = K = F_2, n = 2, I = (X_1)
Write f = X_2^2 + X_2. Every point of Z_K(I) has the form (0,b) with b in F_2, so f vanishes on Z_K(I), and f ∉ I. We show that f ∉ R_4(I). (In fact R_4(I) = (X_1).)

**Key lemma.** Let k be any field. Let p ∈ k[y_0..y_m] be weighted homogeneous of degree e for positive weights w_j. Suppose p(x) = 0 with x in k^{m+1} implies x = 0. Then p(F) ≠ 0 for every nonzero F ∈ k[T]^{m+1}.

*Proof.* Suppose p(F) = 0 with F ≠ 0.
1. For each j, write F_j = T^{d_j} G_j, where G_j(0) ≠ 0 if F_j ≠ 0, and G_j = 0 if F_j = 0.
2. Among the j with F_j ≠ 0, choose j_0 minimising d_j / w_j. Put N = w_{j_0} and r = d_{j_0}. Then r·w_j ≤ N·d_j for every j with F_j ≠ 0, with equality at j_0.
3. Substitute T ↦ T^N (the map `expand N`). This gives F_j(T^N) = (T^r)^{w_j} H_j, where H_j = T^{N d_j - r w_j} G_j(T^N) is a polynomial.
4. Weighted homogeneity gives 0 = p(F)(T^N) = p((T^r)^{w_j} H_j) = T^{re} p(H). Hence p(H) = 0.
5. Evaluate at T = 0: p(H(0)) = 0. By anisotropy H(0) = 0.
6. But H_{j_0}(0) = G_{j_0}(0^N) = G_{j_0}(0) ≠ 0, because N > 0. This is a contradiction. ∎

**Application.** Suppose p(f, f_1..f_m) ∈ (X_1) with p ∈ R_4.
- Apply the k-algebra map φ: F_2[X_1,X_2] → F_2[T] given by X_1 ↦ 0 and X_2 ↦ T. It kills (X_1).
- So p(φf, φf_1, ...) = 0, and φf = T^2 + T ≠ 0.
- This contradicts the key lemma, so f ∉ R_4(I).

Therefore R_4(I) ≠ I(Z_K(I)).

Ludhani's argument factors out a common power of X_2, which only works when the weights are equal. The substitution T ↦ T^N with N = w_{j_0} is what extends it to unequal weights.

**Remark 1 (weights of mixed sign or zero).** Suppose p is weighted homogeneous of degree e and has both a block of negative weight and a block of positive weight.
- If e ≥ 0: the monomials in the negative-weight variables alone have weight < 0, except the constant term. So p restricted to "positive-weight variables = 0" is the constant p(0) = 0. This gives a nontrivial zero.
- If e ≤ 0: the symmetric argument applies.

So anisotropic elements of R_4 have weights all of one sign. Replacing t by t^{-1} reduces the all-negative case to positive weights, so the disproof also holds with nonzero integer weights. A similar argument shows that a weight-0 block can only occur when i = 1. In that case "quasi-homogeneous" is vacuous.

**Remark 2 (the degenerate reading).** Take p = y_1^2 + y_0 y_1 + y_0^3 over F_2.
- It is anisotropic over F_2: its values at (1,0), (0,1) and (1,1) are all 1.
- With u = X_2^2 + X_2, it satisfies p(u, u X_2) = u^2 (X_2^2 + X_2 + u) = 2u^3 = 0.
- But p is weighted homogeneous only for weights (0,0).

So if non-quasi-homogeneous anisotropic polynomials were allowed, f would lie in "R_4(I)" and this example would not refute the conjecture. The disproof therefore depends on the weights being nonzero, which is the standard meaning of quasi-homogeneous.

## Lean
`solution.lean` was accepted by the checker: PASS, id own_arXiv_2411_06325_Conjecture_22_R_4_cas_d7eb9f1f, mode disproof, axioms propext, Classical.choice and Quot.sound only.
- R_4 is modelled with a monotone weight function w : Fin (m+1) → ℕ with positive values. Its level sets are exactly the consecutive blocks with strictly increasing weights.
- Quasi-homogeneity is Mathlib's `IsWeightedHomogeneous w p e`.
- "Only the trivial zero" is `∀ x : K^{m+1}, p(x) = 0 ↔ x = 0`.

## What remains uncertain
- The 1990 original could not be read. If Laksov–Westin meant something other than the standard meaning of quasi-homogeneous (for example, allowed weight 0), the result changes; see Remark 2.
- GitHub searches were partly rate-limited. Zenodo, Semantic Scholar and Palomar were blocked. A web search found no settlement of R_4.

## References
- R. Ludhani, arXiv:2411.06325.
- D. Laksov, K. Westin, *Nullstellensätze; conjectures and counterexamples*, LNM 1420 (1990).
- D. Laksov, Enseign. Math. 33 (1987).
