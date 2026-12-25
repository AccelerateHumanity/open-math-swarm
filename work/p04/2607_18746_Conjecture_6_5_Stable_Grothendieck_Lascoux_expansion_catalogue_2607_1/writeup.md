# Stable Grothendieck–Lascoux expansion (Conjecture 6.5 of arXiv:2607.18746)

**Source.** P. Alexandersson, *Polynomiality of Stretched Schubert Structure Constants and Key Coefficients*, arXiv:2607.18746v2, Conjecture 6.5.

**Verdict.** The conjecture is true. The proof below is complete modulo published results, the essential one being the theorem of Shimozono and Yu that Grothendieck polynomials are nonnegative combinations of Lascoux polynomials. It follows the paper's own proof of the case beta = 0 (Theorem 6.1). The Lean file `draft.lean` contains the statement and the operator identities only; the main theorem is not formalized.

## 1. Conventions and statement

Work in Z[β][x_1, x_2, ...]; s_i exchanges x_i and x_{i+1}; ∂_i f = (f − s_i f)/(x_i − x_{i+1}). Put

- m_i = x_i(1 + βx_{i+1}),
- D_i f = ∂_i((1 + βx_{i+1}) f),
- p_i f = ∂_i(m_i f).

*Grothendieck polynomials*: G_{w_0} = x_1^{n−1} x_2^{n−2} ··· x_{n−1} for the longest w_0 in S_n, and G_{w s_i} = D_i G_w if ℓ(w s_i) < ℓ(w). They are well defined and do not change under S_n ⊂ S_{n+1}.

*Lascoux polynomials*: for a weak composition a, L_a = x^a if a is weakly decreasing ("dominant"), and L_{s_i a} = p_i L_a if a_i > a_{i+1}. Appending zeros to a does not change L_a.

These are the conventions of [SY, (1.1)–(1.13)] and [RY]. The paper itself writes only "connective-K Grothendieck and Lascoux polynomials"; its displayed example for u = 2143 agrees with these conventions (Section 4).

For a permutation u, N\*u is the permutation with Lehmer code N·code(u), followed by zeros.

**Theorem.** Let α ∈ N^h and ζ ∈ Z^h with Nα + ζ ≥ 0 for N ≫ 0, and let w(N) be the permutation with Lehmer code Nα + ζ, followed by zeros. There are positive integers c_j, nonnegative integers e_j, γ_j ∈ N^h and δ_j ∈ Z^h (1 ≤ j ≤ t), all independent of N, with Nγ_j + δ_j ≥ 0 for N ≫ 0 and

  G_{w(N)} = Σ_j c_j β^{e_j} L_{Nγ_j + δ_j}  (N ≫ 0).

Conjecture 6.5 is the case α = code(u), ζ = 0.

**Published input.**

- (SY) [SY, Theorem 1.9]: every G_w is a finite combination of Lascoux polynomials with coefficients in Z_{≥0}[β].
  The formula there is printed without the power of β; Reiner and Yong [RY, Conjecture 1.13] state it with the factor β^{#boxes(P)−ℓ(w)}. Only nonnegativity is used here, and it follows from either reading. By Lemma 3 and homogeneity below, the unique expansion is G_w = Σ_a n_a β^{|a|−ℓ(w)} L_a with n_a ∈ Z and n_a = 0 if |a| < ℓ(w). At β = 1 the L_a still form a basis over Z (the determinants in Lemma 3 are ±1), so n_a is the coefficient in the expansion at β = 1, which is a number of tableaux.
- (WD) The D_i satisfy the braid relations and G_w is well defined and stable [SY, §1.2].

## 2. Lemmas

**Lemma 1 (operators).**

1. p_i f = f if s_i f = f; p_i f is s_i-invariant; p_i² = p_i; p_i(gf) = g p_i(f) if s_i g = g.
2. The p_i satisfy the braid relations.
3. g p_i(f) = p_i((s_i g) f) + ∂_i(g) m_i f for all f, g.
4. If e_h = x_1···x_h and i < h, then e_h D_i(f) = p_i((e_h/x_i) f).

*Proof.* Directly, (x_i − x_{i+1}) p_i f = x_i(1+βx_{i+1}) f − x_{i+1}(1+βx_i) s_i f. If s_i f = f, the right side is (x_i − x_{i+1}) f. Applying s_i changes the sign of both sides, so p_i f is invariant. The rest of (1) follows at once.

(2) Put y_i = x_i/(1+βx_i). Then y_i − y_{i+1} = (x_i − x_{i+1})/((1+βx_i)(1+βx_{i+1})), and dividing the displayed formula by x_i − x_{i+1} gives p_i f = (y_i f − y_{i+1} s_i f)/(y_i − y_{i+1}). Since s_i permutes the y's as it permutes the x's, p_i is the ordinary isobaric divided difference in the variables y. That operator satisfies the braid relations.

(3) From ∂_i(ab) = ∂_i(a) b + (s_i a)∂_i(b) with a = s_i g, b = m_i f, and ∂_i(s_i g) = −∂_i(g): p_i((s_i g) f) = −∂_i(g) m_i f + g p_i(f).

(4) e_h is s_i-invariant, so e_h D_i(f) = ∂_i((1+βx_{i+1}) e_h f) = ∂_i(m_i (e_h/x_i) f). ∎

By (1) and (2), p_v is defined for every permutation v through a reduced word, and p_v p_i = p_{v s_i} if ℓ(v s_i) > ℓ(v), and p_v p_i = p_v otherwise. So p_v p_z = p_{v⋆z}, with ⋆ the 0-Hecke (Demazure) product, which depends only on v and z.

**Lemma 2.** For μ dominant and any v ∈ S_h, p_v x^μ = L_{vμ}, where (vμ)_{v(j)} = μ_j. In particular L_a is well defined. Also L_{a+k(1^h)} = e_h^k L_a for a ∈ N^h.

*Proof.* Write v = v'y with y in the stabilizer of μ, v' of minimal length in its coset, ℓ(v) = ℓ(v') + ℓ(y). A reduced word of y uses simple reflections fixing μ, and these p_i fix x^μ by Lemma 1(1), so p_v x^μ = p_{v'} x^μ. Along a reduced word of v' each step s_i strictly raises the length of the minimal coset representative, so it exchanges entries a_i > a_{i+1}; this is the recursion for L. Conversely every sequence of steps in that recursion is a reduced word of the unique minimal v' with v'μ = a, so L_a does not depend on the choices. The last statement holds as e_h commutes with all p_i, i < h. ∎

**Lemma 3 (basis).** For m ≥ 0 let M_m ⊂ Z[β][x_1..x_h] be the span of the monomials x^b with b ∈ [0,m]^h. Then {L_a : a ∈ [0,m]^h} is a Z[β]-basis of M_m. Hence {L_a : a ∈ N^h} is a Z[β]-basis of Z[β][x_1..x_h], and all expansions are finite.

*Proof.* *p_i preserves M_m.* If f ∈ M_m, then m_i f has degree ≤ m+1 in each of x_i, x_{i+1} and ≤ m in the other variables. For a > b, ∂_i(x_i^a x_{i+1}^b) is the sum of the x_i^c x_{i+1}^d with c + d = a+b−1 and b ≤ c, d ≤ a−1 (for a < b it is minus the analogous sum). So ∂_i(m_i f) ∈ M_m. Therefore L_a ∈ M_m for a ∈ [0,m]^h.

*β = 0.* Let κ_a = L_a|_{β=0}, π_i = p_i|_{β=0}. For a weak composition b let b⁺ be its decreasing rearrangement and ℓ(b) = #{i<j : b_i < b_j}. If b_i ≥ b_{i+1}, π_i x^b is the sum of the monomials x^{b − t(ε_i − ε_{i+1})}, 0 ≤ t ≤ b_i − b_{i+1}. If b_i < b_{i+1}, it is minus the sum of the monomials strictly between x^b and x^{s_i b} on this string. Interior points c of a string have c⁺ strictly below b⁺ in dominance order. So, modulo monomials with exponent strictly lower in dominance order after sorting (a span that π_i preserves), π_i acts by x^b ↦ x^b + x^{s_i b}, x^b, 0 when b_i >, =, < b_{i+1}. By induction on ℓ(a), modulo that span, κ_a = x^a + (terms x^b with b⁺ = a⁺ and ℓ(b) < ℓ(a)): if a_i > a_{i+1}, then ℓ(s_i a) = ℓ(a) + 1, and the terms coming from b have ℓ ≤ ℓ(b)+1 < ℓ(a)+1. So the matrix of the κ_a (a ∈ [0,m]^h) in the monomials of [0,m]^h is unitriangular for a suitable total order, and its determinant is ±1.

*General β.* With deg x_i = 1 and deg β = −1, m_i is homogeneous of degree 1 and p_i has degree 0, so L_a is homogeneous of degree |a|. The coefficient of x^b in L_a is thus an integer times β^{|b|−|a|}, and it vanishes if |b| < |a|. The square matrix (coefficient of x^b in L_a), a, b ∈ [0,m]^h, is block triangular with respect to |·|, and its diagonal blocks are those for β = 0. Its determinant is ±1, a unit of Z[β]. ∎

**Lemma 4 (dominant sorting).** There are v ∈ S_h, a ∈ N^h weakly decreasing and b ∈ Z^h, independent of N, such that for N ≫ 0, Na + b is dominant and nonnegative and

  G_{w(N)} = D_{i_1} ··· D_{i_k} x^{Na+b},  with s_{i_1}···s_{i_k} a fixed reduced word of v, all i_j < h.

Here a is the decreasing rearrangement of α.

*Proof.* Write c(N) = Nα + ζ. The value w(N)(j) is the (c_j(N)+1)-st smallest positive integer not among w(N)(1), ..., w(N)(j−1), so it equals c_j(N) + 1 + r, where r < j is the number of earlier values smaller than it. By induction the earlier values are affine in N for N ≫ 0. The integer r is determined by finitely many comparisons between functions affine in N, each eventually constant. So w(N)(j) is eventually affine with slope α_j, and the relative order of the first h values is eventually constant.

Let σ(N) have the same first h values in decreasing order t_1 > ... > t_h, and agree with w(N) after position h, where w(N) is increasing because its code vanishes there. All t_r − 1 values smaller than t_r occur after position r, so code(σ(N)) = (t_1 − 1, ..., t_h − 1, 0, ...), which is weakly decreasing and affine in N. Sorting the first h values of w(N) into decreasing order by successive adjacent transpositions, each removing an ascent at some position < h, is a fixed procedure and raises the length by 1 in each step. Read backwards, the definition gives G_{w(N)} = D_{i_1}···D_{i_k} G_{σ(N)}, with word independent of N, and reduced since each step changes the length by 1.

It remains to see that G_σ = x^{code(σ)} for σ ∈ S_n with weakly decreasing code λ. Use downward induction on |λ|. If λ_1 > λ_2 > ... > λ_n = 0, then λ_i ≥ n − i, so σ = w_0. Otherwise let i be the least index with λ_i = λ_{i+1}. Then λ + ε_i is weakly decreasing and λ_i = λ_{i+1} ≤ n − i − 1, so λ + ε_i is the code of some σ' ∈ S_n. It has a descent at i, and code(σ's_i) is obtained from (…, λ_i + 1, λ_{i+1}, …) by replacing the two entries by (λ_{i+1}, λ_i + 1 − 1), which gives λ. So σ = σ's_i, and by induction G_σ = D_i(x_i x^λ) = p_i(x^λ) = x^λ, as x^λ is s_i-invariant. ∎

**Lemma 5 (fixed operators, large dominant exponent).** Let a ∈ N^h be weakly decreasing, F ∈ Z[β][x_1..x_h], and let T be a fixed finite composition of operators p_i (i < h) and multiplications by polynomials. There are finitely many pairs (γ_j, δ_j) ∈ N^h × N^h, distinct, with γ_j a permutation of a, and nonzero d_j ∈ Z[β], independent of N, with

  T(x^{Na} F) = Σ_j d_j L_{Nγ_j+δ_j}  (N ≫ 0).

*Proof.* By Lemma 1(3), applied repeatedly, and by p_v p_i ∈ {p_{v s_i}, p_v}, T(f) = Σ_{v∈S_h} p_v(g_v f) with fixed polynomials g_v.

Split {1..h} into the maximal intervals on which a is constant, and let W be the group of permutations preserving each interval. Applying Lemma 3 in the variables of each interval and taking the tensor product over Z[β], the products of Lascoux polynomials of the intervals form a Z[β]-basis of Z[β][x_1..x_h]. Such a product equals p_z x^δ with z ∈ W and δ ∈ N^h weakly decreasing on each interval: use Lemma 2 in each interval, and that operators p_i of one interval commute with multiplication by polynomials in the variables of the others. So there is a finite, fixed expansion g_v F = Σ d_{v,z,δ} p_z x^δ.

For z ∈ W, x^{Na} is invariant under all s_i occurring in z, so x^{Na} p_z x^δ = p_z x^{Na+δ}. For N ≫ 0 every Na + δ is dominant: inside an interval because δ is, and between intervals because a strictly decreases there. By Lemma 2,

  T(x^{Na}F) = Σ d_{v,z,δ} p_{v⋆z} x^{Na+δ} = Σ d_{v,z,δ} L_{N·(v⋆z)a + (v⋆z)δ}.

Collect equal pairs ((v⋆z)a, (v⋆z)δ) and drop zero coefficients. ∎

## 3. Proof of the theorem

Take v, a, b and the word i_1...i_k from Lemma 4. By Lemma 1(4) applied k times, e_h being invariant under all s_i with i < h,

  e_h^k G_{w(N)} = T(x^{Na+b}),  T = p_{i_1}∘(e_h/x_{i_1})∘ ··· ∘p_{i_k}∘(e_h/x_{i_k}).

Fix N_0 with N_0 a + b ≥ 0 and put F = x^{N_0 a + b}. Apply Lemma 5 with exponent N − N_0. For N ≫ 0,

  e_h^k G_{w(N)} = Σ_{j∈J} d_j L_{Nγ_j + δ'_j},  (∗)

where J is finite, 0 ≠ d_j ∈ Z[β], γ_j ∈ N^h is a permutation of a, δ'_j ∈ Z^h, all fixed, and the pairs (γ_j, δ'_j) are distinct. For N ≫ 0 the indices Nγ_j + δ'_j are then pairwise distinct.

By (SY), G_{w(N)} = Σ_c P_{N,c}(β) L_c with P_{N,c} ∈ Z_{≥0}[β], a finite sum over weak compositions. By Lemma 4, G_{w(N)} ∈ Z[β][x_1..x_h]. By Lemma 3 it has an expansion using only c ∈ N^h. Expansions are unique (Lemma 3 for a larger number of variables), so P_{N,c} = 0 unless c ∈ N^h. Multiplying by e_h^k and using Lemma 2,

  e_h^k G_{w(N)} = Σ_{c∈N^h} P_{N,c}(β) L_{c+k(1^h)}.

Compare with (∗) in the basis of Lemma 3. For N ≫ 0 and every j ∈ J, the coefficient d_j ≠ 0 must be some P_{N,c} with c = Nγ_j + δ_j, δ_j := δ'_j − k(1^h). So Nγ_j + δ_j ≥ 0 and d_j ∈ Z_{≥0}[β], and no other P_{N,c} is nonzero. Therefore

  G_{w(N)} = Σ_{j∈J} d_j(β) L_{Nγ_j+δ_j}  (N ≫ 0).

Write each d_j as a sum of terms cβ^e with c a positive integer and e ≥ 0, and list these terms separately, repeating (γ_j, δ_j) if necessary. This is the assertion. ∎

(By homogeneity, each d_j is in fact a single term c β^e with e = |Nγ_j+δ_j| − ℓ(w(N)); this is not needed.)

## 4. Checks by computer

`verify.py` uses exact integer arithmetic. It tests the identities of Lemma 1 on random polynomials, computes the affine expansion by the algorithm of Lemma 5, and compares it with a direct Lascoux expansion of G_{N\*u}. For small cases G_{N\*u} is also computed from the definition, starting at w_0. Results:

- `python3 verify.py 4 6`: for all 20 permutations of S_4 whose code has at least two entries up to the last nonzero one, the predicted expansion equals the direct one for every 1 ≤ N ≤ 6. For u = 2143, code (1,0,1), it is L_(N,0,N) + L_(N+1,0,N−1) + βL_(N+1,0,N), as in the paper.
- `python3 verify.py 5 3`: the same for all 115 such permutations of S_5 and N ≤ 3. The prediction holds for 112 of them from N = 1, and from N = 2 for the codes (1,0,0,1), (2,0,0,1), (2,1,0,1). At most 7 terms occur and all coefficients are positive.

These runs support the argument; the proof does not depend on them.

## 5. What is and is not established

- The proof relies on [SY, Theorem 1.9] for positivity. The signed statement (d_j ∈ Z[β], possibly negative) is proved here without it.
- `draft.lean` compiles. It has the full statement and proofs of Lemma 1(1), (3), (4), but the theorem itself is left as `sorry`. A complete formal proof would need a formal proof of the Shimozono–Yu theorem.
- Prior art: searches of the web and of several trackers found no earlier proof. GitHub's free-text search was rate-limited, and Zenodo, the Palomar registry and Semantic Scholar could not be opened, so these were not searched.

## References

- P. Alexandersson, arXiv:2607.18746v2 (2026).
- [SY] M. Shimozono, T. Yu, *Grothendieck-to-Lascoux expansions*, Trans. AMS 376 (2023), 5181–5220; arXiv:2106.13922.
- [RY] V. Reiner, A. Yong, *The "Grothendieck to Lascoux" conjecture*, arXiv:2102.12399.
