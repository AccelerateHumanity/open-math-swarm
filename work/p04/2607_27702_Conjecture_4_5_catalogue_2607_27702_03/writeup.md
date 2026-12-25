# arXiv:2607.27702, Conjecture 4.5: the suggested bound B(k) = floor(k/2) + floor(k/6) fails at k = 18

**Source.** H. Bachmann, J. Yu, *Schur Eisenstein series and Schur MacMahon series*, arXiv:2607.27702, §4.2–4.3: Conjecture 4.5, formula (4.16), and the table in §4.3.

## Statement and conventions (checked against the paper)

- M = Q[E2, E4, E6] ⊂ Q[[q]], with E2 = 1 − 24Σσ1(n)qⁿ, E4 = 1 + 240Σσ3(n)qⁿ, E6 = 1 − 504Σσ5(n)qⁿ.
  F_{≤k}M is the Q-span of the monomials E2^a E4^b E6^c with 2a+4b+6c ≤ k, and F_{≤k}M_Z = F_{≤k}M ∩ Z[[q]].
- Φ_g : Λ → M is the specialisation x_m ↦ q^m/(1−q^m)², g(λ) = Φ_g(s_λ), and A_r = Φ_g(e_r) is MacMahon's series.
- **Conjecture 4.5.** There is an explicit function B(k) such that F_{≤k}M_Z ⊆ Σ_{|λ|≤B(k)} Z g(λ) for every k ≥ 0.
  The authors write that their computations for k ≤ 16 "suggest the explicit choice (4.16): B(k) = ⌊k/2⌋ + ⌊k/6⌋".
  The §4.3 table gives the least such n for k = 4,…,16 as 2,4,5,6,8,9,10. It also says that the obstruction to n = k/2 is 3-primary in every computed case.

Conjecture 4.5 asks only for *some* explicit B(k). Since F_{≤k}M_Z has finite rank, it is equivalent to Main Conjecture D (G_Z = M_Z) up to the word "explicit". **This note does not settle Conjecture 4.5.** It shows that the explicit choice (4.16) is not a valid bound, and it extends the table.

## Result

Let B_min(k) be the least n with F_{≤k}M_Z ⊆ L_n := Σ_{|λ|≤n} Z g(λ).

| k | 2 | 4 | 6 | 8 | 10 | 12 | 14 | 16 | **18** | **20** | **22** | **24** |
|---|---|---|---|---|---|---|---|---|---|---|---|---|
| B_min(k) | 1 | 2 | 4 | 5 | 6 | 8 | 9 | 10 | **13** | **14** | **15** | **17** |
| ⌊k/2⌋+⌊k/6⌋ | 1 | 2 | 4 | 5 | 6 | 8 | 9 | 10 | 12 | 13 | 14 | 16 |

For k ≤ 16 the values match the paper exactly, including the indices 1,3,3,9,81,729,6561 at n = k/2. From k = 18 on, (4.16) is too small by one.

**Theorem (certified).** For (k, n) = (18, 12), (20, 13), (22, 14) there is an f ∈ F_{≤k}M ∩ Z[[q]] with f ∉ Σ_{|λ|≤n} Z g(λ). So the choice B(k) = ⌊k/2⌋+⌊k/6⌋ in (4.16) does not satisfy the inclusion of Conjecture 4.5 at k = 18, 20, 22. In each case the obstruction is 3-adic (the certifying functional has denominator 3).

The upper bounds B_min(18..24) ≤ 13, 14, 15, 17, and B_min(24) ≥ 17, come from the PARI lattice computation. They are not independently certified; only the three lower bounds above are certified.

Side remark (PARI only): at k = 20 the index [F_{≤20}M_Z : F_{≤20}M_Z ∩ L_{10}] equals 5811307335 = 3^19·5. So for the naive bound n = k/2 the obstruction stops being purely 3-primary at k = 20. The obstruction to the formula (4.16) at k = 18, 20, 22 is still 3-adic.

## Proof of the theorem (certificate)

1. **Reduction to products of A_r.** Over Z, {s_λ : λ ⊢ d} and {e_μ : μ ⊢ d} are both bases of Λ_Z^d. Φ_g is additive, and Φ_g(e_μ) = A_{μ1}⋯A_{μℓ}. Hence L_n = Σ_{|μ|≤n} Z A_μ, with A_∅ = 1. The paper uses this too: G_Z = Z[A1, A2, …].
2. **Certificate.** For each case the file cert_k{K}.json contains:
   - a truncated series f (coefficients of q^0..q^N, N = 170 or 200);
   - integers c_μ (|μ| ≤ n+1) with Σ c_μ A_μ = f to O(q^{N+1});
   - rationals r_{abc} (2a+4b+6c ≤ K) with Σ r_{abc} E2^aE4^bE6^c = f to O(q^{N+1});
   - a rational vector y with y·A_μ ∈ Z for every μ with |μ| ≤ n, but y·f ∉ Z (denominator 3).
3. **Why this proves the theorem.** Set F := Σ c_μ A_μ, an exact power series.
   - F lies in Z[[q]], because each A_μ has integer coefficients.
   - F lies in F_{≤2(n+1)}M, by the paper's Theorem 2.7(v): Φ_g maps degree d into F_{≤2d}M. This is also classical for products of MacMahon series.
   - Let E := Σ r_{abc} E2^aE4^bE6^c ∈ F_{≤K}M ⊆ F_{≤2(n+1)}M. Then F and E agree up to q^N.
   - The truncations of the monomials of weight ≤ 2(n+1) have full rank, checked modulo 10^9+7. So truncation to q^0..q^N is injective on F_{≤2(n+1)}M. Hence F = E ∈ F_{≤K}M ∩ Z[[q]].
   - Suppose F were in L_n, say F = Σ_{|μ|≤n} d_μ A_μ with d_μ ∈ Z. Applying y to truncations gives y·F = Σ d_μ (y·A_μ) ∈ Z. But y·F = y·f ∉ Z, a contradiction.
4. **Verification.** verify_cert.py is pure Python with exact integers and fractions and no PARI. It recomputes σ_k, E2, E4, E6, the x_m, A_r and all A_μ from scratch and checks the four items above. Output for K = 18:
   ```
   1. f = integer combination of 231 products A_mu with |mu| <= 13 : OK
   2. f agrees to O(q^171) with a Q-combination of monomials of weight <= 18: OK
   3. truncated monomials of weight <= 26 have full rank 123 mod p: truncation injective on F_{<=26}M: OK
   4. y(A_mu) in Z for all 272 partitions mu with |mu| <= 12 ; y(f) has denominator 3 : OK
   ```
   The checks for K = 20 (n = 13) and K = 22 (n = 14) also pass.

## Method for the table (lattice.py, lattice2.py; PARI via cypari2)

- Truncate at N coefficients and check that the truncated generators of L_n have rank dim F_{≤2n}M. With Theorem 4.1, L_n ⊗ Q = F_{≤2n}M, so truncation is injective on F_{≤2n}M.
- S_k is the saturation, in Z^{N+1}, of the span of the weight-≤k monomials (`matrixqz`). It contains the truncation of F_{≤k}M_Z.
- B_min(k) is the least n with S_k ⊆ L_n. Containment in some L_n also shows that S_k equals the truncation of F_{≤k}M_Z, because every element of L_n is a genuine integral quasimodular form.
- lattice.py uses a direct HNF. lattice2.py works in coordinates with respect to a Q-basis of generators, scaled by their common denominator D, and uses HNF mod D. The two methods agree on all k ≤ 22.

## What remains open / caveats

- Conjecture 4.5 itself (existence of some explicit B), and Main Conjecture D, remain open.
- The data B_min(k) − k/2 = 0,0,1,1,1,2,2,2,4,4,4,5 for k = 2,…,24 does not suggest an obvious closed form.
- A Lean formalisation is only drafted (draft.lean: the statement that (4.16) fails, with `sorry`). The certificate involves about 60-digit integers in about 170 q-coefficients, which is beyond a kernel-checked proof without native_decide.
- Prior art: our prior-art lookup and a web search found no settlement. GitHub search was rate-limited. A tracker entry ("Left to Solve" PR 274380, "proof, outcome pending") names this paper, but I could not open it (no repository access). Zenodo, Semantic Scholar and Palomar were blocked.

## Files

lattice.py, lattice2.py (computation); gen_cert.py (certificate generation); verify_cert.py (independent check); cert_k18.json, cert_k20.json, cert_k22.json; output_*.txt; draft.lean.
