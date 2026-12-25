# Stable Grothendieck–Lascoux expansion (Conjecture 6.5 of arXiv:2607.18746)

**Source.** P. Alexandersson, *Polynomiality of Stretched Schubert Structure Constants and Key Coefficients*, arXiv:2607.18746v2, Conjecture 6.5.

**Verdict.** The conjecture is true. The proof below is self-contained: it does not use the Shimozono-Yu theorem but contains a direct proof of the positivity it needs. It is fully formalized in `solution.lean` (accepted by the checker as `own_arXiv_2607_18746_Conjecture_6_5_2dc4f77e`, axioms `propext`, `Classical.choice`, `Quot.sound`).

An earlier version of this note followed the paper's proof for beta = 0 (Theorem 6.1) and quoted [SY, Theorem 1.9] for positivity. That argument, which is the one reviewed in `referee.md`, is replaced by the one below, which is the one checked in Lean. `draft.lean` is the superseded draft. The Lean file states and proves Conjecture 6.5; the theorem of Section 1 for affine families Nα + ζ follows from the same argument (the lemma `Sm_Gc` is proved for affine families).

## 1. Conventions and statement

Work in Z[β][x_1, x_2, ...]; s_i exchanges x_i and x_{i+1}; ∂_i f = (f − s_i f)/(x_i − x_{i+1}). Put

- m_i = x_i(1 + βx_{i+1}),
- D_i f = ∂_i((1 + βx_{i+1}) f),
- p_i f = ∂_i(m_i f).

*Grothendieck polynomials*: G_{w_0} = x_1^{n−1} x_2^{n−2} ··· x_{n−1} for the longest w_0 in S_n, and G_{w s_i} = D_i G_w if ℓ(w s_i) < ℓ(w). They are well defined and do not change under S_n ⊂ S_{n+1}.

*Lascoux polynomials*: for a weak composition a, L_a = x^a if a is weakly decreasing ("dominant"), and L_{s_i a} = p_i L_a if a_i > a_{i+1}. Appending zeros to a does not change L_a.

These are the conventions of [SY, (1.1)–(1.13)] and [RY]. The paper itself writes only "connective-K Grothendieck and Lascoux polynomials"; its displayed example for u = 2143 agrees with these conventions (Section 7).

For a permutation u, N\*u is the permutation with Lehmer code N·code(u), followed by zeros.

**Theorem.** Let α ∈ N^h and ζ ∈ Z^h with Nα + ζ ≥ 0 for N ≫ 0, and let w(N) be the permutation with Lehmer code Nα + ζ, followed by zeros. There are positive integers c_j, nonnegative integers e_j, γ_j ∈ N^h and δ_j ∈ Z^h (1 ≤ j ≤ t), all independent of N, with Nγ_j + δ_j ≥ 0 for N ≫ 0 and

  G_{w(N)} = Σ_j c_j β^{e_j} L_{Nγ_j + δ_j}  (N ≫ 0).

Conjecture 6.5 is the case α = code(u), ζ = 0.

## 2. Notation and operator identities

Write ω_r = x_1···x_r, m_i = x_i(1+βx_{i+1}), T_i = 1+βx_i, and sh for the shift x_i ↦ x_{i+1}. For f invariant under s_i, p_i(gf) = f p_i(g). Direct computation gives

1. p_i is idempotent, its image is s_i-invariant, and the p_i satisfy the braid relations;
2. x_i p_i f = p_i(x_{i+1} f) + m_i f, and T_i p_i f = p_i(T_{i+1} f) + β m_i f;
3. x_{i+1}T_i p_i f = p_i(m_i f) − m_i f;
4. if s_i f = f, then p_i(x_{i+1}T_i f) = 0 and p_i(x_{i+1} f) = −βx_i x_{i+1} f;
5. D_i(x_i f) = p_i f, and D_{i+1} p_i p_{i+1} = p_i p_{i+1} D_i.

Let E_j = p_{j−1}···p_1 (so E_1 = id). By (1), p_i L_a is L_{s_i a} if a_i > a_{i+1}, and L_a otherwise. Hence, if y ≥ all entries of b, then x_1^y sh(L_b) = L_{(y,b)}, and E_j L_{(y,b)} is again a Lascoux polynomial. If i is the first position of the largest entry y of b, then L_b = E_i(x_1^y sh L_{b'}), where b' is b with that entry removed.

## 3. ω_r L_b is a positive combination of Lascoux polynomials

For a word W in the letters S, T of length r define operators Z_W on polynomials by Z_∅ = id,

  Z_{SW}(f) = x_1 Z⁺_W(f),  Z_{TW}(f) = p_{|W|}···p_1(T_1 Z⁺_W(f)),

where Z⁺_W is Z_W with all indices raised by 1. So Z_{S^r} is multiplication by ω_r. For a word W starting with S^k T (or W = S^k) and j ≤ k, let W_j be W with its j-th letter changed to T.

**Lemma A.** For all g, with r = |W|,

  Z_W(p_r···p_1 g) = p_r···p_1 Z⁺_W(g) + [T ∈ W] β p_{r−1}···p_1(x_1 Z⁺_W(g)) + Σ_{j≤k} p_{j−1}···p_1(x_1 Z⁺_{W_j}(g)).

*Proof.* Induction on r. For W = SV write p_r···p_1 g = (p_r···p_2)(p_1 g), use the statement for V, and move x_1 inwards by x_1 p_1 = p_1 x_2 + m_1; the term with m_1 is the new term j = 1. For W = TV the first term of the statement for V gives, by T_1 p_1 = p_1 T_2 + βm_1 and the braid relations, the two terms claimed. The other terms have the form p_{r−1}···p_1 (p_j···p_2)(T_1 x_2 p_1 h) with j < r. By (3), T_1 x_2 p_1 h = (p_1 − 1)(m_1 h), and p_{r−1}···p_1 p_j···p_2 = (p_{j−1}···p_1)(p_{r−1}···p_1) absorbs p_1 on the right, so they vanish. ∎

For y ≥ 0 put α(f) = p_r···p_1(x_1^y sh f) and e_j(f) = E_j(x_1^{y+1} sh f). Lemma A with g = x_1^y sh f reads

  Z_W(αf) = αZ_W(f) + [T ∈ W] β e_r Z_W(f) + Σ_{j≤k} e_j Z_{W_j}(f).  (1)

By (4) and the braid relations, α e_j = −β e_j e_r for j ≤ r.  (2)

**Lemma B.** Define K^0_W = Z_W(f) and K^{q+1}_W = α^{q+1}Z_W(f) + Σ_{j≤k} e_j K^q_{W_j}. Then Z_W(α^{q+1}f) = K^{q+1}_W + [T ∈ W] β e_r K^q_W for q ≥ 0.

*Proof.* Induction on q, using (1); all terms produced by α e_j cancel by (2) against the terms β e_r of the words W_j and of W. ∎

**Proposition C.** Let b_1 ≥ ... ≥ b_r and b_{r+1} ≥ b_{r+2} ≥ ..., let M ≥ all b_i, and let |W| = r. Then Z_W(L_b) is a combination, with coefficients in Z_{≥0}[β], of Lascoux polynomials L_c with all c_i ≤ M+1, such that M+1 occurs among c_1, ..., c_r if it occurs at all.

*Proof.* Induction on r and on the length of b. For r = 0 there is nothing to prove.

*Case b_{r+1} ≤ b_1.* Then m = b_1 is the largest entry; let L_b = x_1^m sh L_{b'}. If W = SV, then Z_W(L_b) = x_1^{m+1} sh(Z_V L_{b'}), and the claim follows from the one for (r−1, b'), whose indices have entries ≤ m+1. If W = TV, then Z_W(L_b) = p_{r−1}···p_1(x_1^m T_1 sh(Z_V L_{b'})). For a term L_c of Z_V L_{b'} with all c_i ≤ m this gives E_r L_{(m,c)} + βE_r L_{(m+1,c)}. If m+1 occurs in c, its first occurrence is at some i ≤ r−1, so L_c = E_i(x_1^{m+1} sh L_{c'}), and the term is E_i p_{r−1}···p_1(T_1 x_2 (x_1x_2)^m sh² L_{c'}) = 0 by the braid relations and (4).

*Case y = b_{r+1} > b_1.* Let y be repeated exactly q+1 times from position r+1 on, and let b° be b with these entries removed. All entries of b° are < y, and L_b = α^{q+1} L_{b°}. By induction the Z_V(L_{b°}), |V| = r, are positive with indices having entries ≤ y. Now α inserts an entry y, and e_j inserts an entry y+1 at a position ≤ j ≤ r. So by Lemma B all terms are positive and have the stated form. ∎

**Corollary D.** ω_r L_b is a combination of Lascoux polynomials with coefficients in Z_{≥0}[β], for every b.

*Proof.* If b_i < b_{i+1} for some i ≠ r, then L_b = p_i L_{s_i b} and ω_r commutes with p_i; so we may use induction on the number of pairs i < j with b_i < b_j. If there is no such i, take W = S^r in Proposition C. ∎

## 4. Uniformity in affine families

Order the affine functions Nγ+δ by their values for N ≫ 0, that is, order the pairs (γ, δ) lexicographically. This is a linear order, y < z implies y+1 ≤ z, and finitely many comparisons are correct for all N ≫ 0. Every step in Section 3 depends only on comparisons between entries, on adding 1 to entries and on moving them. So all statements hold for families b = b(N) with affine entries, with a fixed finite list of terms c_j β^{e_j} L_{b_j(N)} and N ≫ 0. Let 𝒮 be the set of sequences of polynomials that for N ≫ 0 have such a positive expansion. Then 𝒮 is closed under sums, multiplication by β, all p_i and multiplication by all ω_r.

## 5. A positive recursion for Grothendieck polynomials

For a code c = (c_1, ..., c_h, 0, ...) let j ≤ h be the first position of the smallest entry z among c_1, ..., c_h, and let ĉ have the h−1 entries c_i − z − 1 (i < j) and c_{i+1} − z (j ≤ i < h).

**Lemma E.** Define 𝔊_0 = 1 and 𝔊_h(c) = ω_{j−1} p_j p_{j+1}···p_{h−1}(ω_h^z 𝔊_{h−1}(ĉ)). If w has code c, then G_w = 𝔊_h(c).

*Proof.* (a) 𝔊_{h+1}(c) = 𝔊_h(c) if c_{h+1} = 0, by induction, since 𝔊_h(c) is invariant under s_i for i > h. (b) For the code (n−1, ..., 1, 0) one gets x_1^{n−1}···x_{n−1}. (c) If c_i > c_{i+1} and c' is the code of ws_i, that is c' = (..., c_{i+1}, c_i − 1, ...), then 𝔊(c') = D_i 𝔊(c). For i+1 = j this is ĉ' = ĉ together with D_i(ω_i f) = ω_{i−1} p_i f. For i+1 < j, D_i commutes with everything until it reaches 𝔊(ĉ), and for i > j it becomes D_{i−1} there by (5) of Section 2; use induction. Every permutation is reached from some w_0 by steps (c), so the lemma follows. ∎

(This is the analogue of the orthodontia formula: only the operators p_i and the dominant monomials ω_r occur.) With Corollary D it shows that every G_w is a combination of Lascoux polynomials with coefficients in Z_{≥0}[β].

## 6. Proof of the theorem

Let c(N) = Nα + ζ. The position j, the entry z and the code ĉ are affine families for N ≫ 0, so 𝔊_h(c(N)) is obtained by a fixed recursion of depth h. The factors ω_h^{z(N)} are invariant under all operators applied inside, so they can be moved to the right, where they form one monomial x^{ν(N)} with ν(N) weakly decreasing and affine. Precisely, one shows by induction on h that the sequence 𝔊_h(c(N)) x^{ν(N)} is in 𝒮 for every weakly decreasing affine ν that is constant on the first h positions. Here x^{ν} commutes with p_j, ..., p_{h−1}, and ω_h^z x^ν is a monomial of the same kind for h−1. For h = 0 it is L_{ν(N)}. In the induction step apply p_{h−1}, ..., p_j and ω_{j−1}, under which 𝒮 is closed. With ν = 0 this is the theorem. ∎

## 7. Checks

- `solution.lean` proves the statement of Conjecture 6.5, including the existence of the Grothendieck and Lascoux polynomials defined by the recursions of Section 1, and the existence and uniqueness of the permutation N\*u. Correspondence: Lemma A is `Zop_Es`, (1) is `Zop_al`, (2) is `al_el`, Lemma B is `Zop_al_iter`, Proposition C is `ZPos`, Corollary D is `Sm_om`, Lemma E is `Gc_stable`, `Gc_longest`, `Gc_step` and `exists_perm`, Section 6 is `Sm_Gc` and `solution`.
- `verify_recursion.py` (β = 1, which loses nothing by homogeneity) checks Lemma E for all codes in S_3, S_4, S_5, and Proposition C for all admissible b in {0,1,2}^5, all r ≤ 4 and all W.
- `verify.py` compares the affine expansion with direct Lascoux expansions of G_{N\*u}, for S_4 with N ≤ 6 and S_5 with N ≤ 3, using the algorithm of the earlier version of this note. For u = 2143 the result is L_(N,0,N) + L_(N+1,0,N−1) + βL_(N+1,0,N), as in the paper.
- Prior art: searches of the web and of several trackers found no earlier proof. GitHub's free-text search was rate-limited, and Zenodo, the Palomar registry and Semantic Scholar could not be opened, so these were not searched. Whether the proof of positivity in Sections 3 and 5 is known in the literature on orthodontia formulas or products with Lascoux polynomials was not checked.

## References

- P. Alexandersson, arXiv:2607.18746v2 (2026).
- [SY] M. Shimozono, T. Yu, *Grothendieck-to-Lascoux expansions*, Trans. AMS 376 (2023), 5181–5220; arXiv:2106.13922.
- [RY] V. Reiner, A. Yong, *The "Grothendieck to Lascoux" conjecture*, arXiv:2102.12399.
