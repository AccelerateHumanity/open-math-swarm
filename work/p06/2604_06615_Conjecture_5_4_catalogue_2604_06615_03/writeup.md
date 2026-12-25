# Conjecture 5.4 of arXiv:2604.06615 is false

**Source.** Candice X. T. Zhang, *Newton polytopes of immanants of some combinatorial matrices*, arXiv:2604.06615v2 (13 May 2026), Section 5, p. 17.

**Statement (Conjecture 5.4).** "Given a positive integer k, let λ be a partition of rank k. Then for any partition ν of k, the polynomial N(Imm_ν G_λ) is Lorentzian."

Conventions of the paper: λ has rank k if (k,k) ∈ λ and (k+1,k+1) ∉ λ. With α_i = λ_i − i and β_i = λ'_i − i, the Giambelli matrix is G_λ = (s_{(α_i|β_j)}), i,j = 1..k, where (a|b) is the hook (a+1, 1^b). Imm_ν A = Σ_σ χ^ν(σ) Π a_{i,σ(i)}. Symmetric functions are taken in finitely many variables. N(Σ c_α x^α) = Σ c_α x^α/α!. A homogeneous polynomial of degree d with nonnegative coefficients is Lorentzian iff its support is M-convex and all its derivatives of order d−2 are quadratic forms with at most one positive eigenvalue. The author reports a check for |λ| ≤ 9.

**Verdict.** False. For λ = (3,3,3,3) and ν = (2,1), N(Imm_ν G_λ) is not Lorentzian in any number n ≥ 4 of variables.

## Proof

λ = (3,3,3,3) has rank 3 and Frobenius notation (2,1,0 | 3,2,1). The character χ^(2,1) of S_3 is 2 at the identity, 0 at transpositions, −1 at 3-cycles. Write H_ab = s_(a|b). Then

f = Imm_(2,1) G_λ = 2 H_23 H_12 H_01 − H_22 H_11 H_03 − H_21 H_13 H_02,  deg f = 12.

**Coefficients of a hook.** If a monomial of degree a+b+1 uses exactly m different variables, its coefficient in H_ab is C(m−1, b): the smallest letter is in the corner, the leg is any b-subset of the other m−1 letters, and the remaining letters fill the arm in weakly increasing order. Multiplying out in four variables gives

| exponent | (6,3,2,1) | (5,4,2,1) | (5,3,3,1) | (5,3,2,2) | (4,4,3,1) | (4,4,2,2) | (4,3,3,2) |
|---|---|---|---|---|---|---|---|
| coefficient of f | 0 | 0 | 2 | 3 | 3 | 6 | 16 |

f is symmetric, so permuted exponents have the same coefficients.

**The derivative.** Let D = ∂_1^4 ∂_2^3 ∂_3^2 ∂_4, of order 10 = d−2. Since ∂_i(x^α/α!) = x^(α−e_i)/(α−e_i)!, the (i,j) entry of the Hessian of D N(f) is the coefficient of x^((4,3,2,1)+e_i+e_j) in f. For i,j ≤ 4 this is

    Q = [ 0  0  2  3 ]
        [ 0  0  3  6 ]
        [ 2  3  3 16 ]
        [ 3  6 16 16 ]

**Two positive eigenvalues.** Let v = (12,−6,1,0) and w = (−6,4,0,1). Then vᵀQv = 15, vᵀQw = 16, wᵀQw = 28, and 15·28 − 16² = 164 > 0. So Q is positive definite on the plane spanned by v and w, and has at least two positive eigenvalues.

For n > 4, setting x_5 = … = x_n = 0 turns f(x_1..x_n) into f(x_1..x_4), so Q is a principal block of the n×n Hessian. Extending v, w by zeros gives a positive definite plane there too. Hence the condition on quadratic forms fails for every n ≥ 4, and N(f) is not Lorentzian. ∎

## Checks

- **Lean.** `solution.lean` was accepted by the project checker as `¬ Statement` (id `own_arXiv_2604_06615_Conjecture_5_4_64f1d20b`; axioms propext, Classical.choice, Quot.sound). It defines Schur polynomials by semistandard tableaux, characters of S_k by the Frobenius formula, and "at most one positive eigenvalue" by the roots of the characteristic polynomial. The theorem `not_isLorentzian` covers every n ≥ 4. `gen.py` assembles the file from `head.lean`, `tail.lean` and generated tableau lists.
- **`verify.py`** recomputes Q and the Gram matrix in exact integers by listing hook tableaux. Two earlier scripts found the same coefficients, one from h/e products and one from bialternants.
- **`scan.py`** (floating-point eigenvalues, d variables) tests every partition of rank ≥ 2 and size d ≤ 13, with every ν. It finds no failure for d ≤ 11, in agreement with the author's check up to 9. For d = 12 the only failure is the one above. For d = 13 the failures are (4,3,3,3) and (3,3,3,3,1), both with ν = (2,1). These scan results are numerical and are not part of the proof.

## Remarks

- The counterexample does not contradict nonnegativity or M-convexity of the support: the scan tests both for f and finds no violation. Only the eigenvalue condition fails.
- The dominance-largest exponent in f is (5,3,3,1), not λ. So "λ-permutahedron" in Theorem 1.5 of the paper cannot mean the permutahedron P_λ of the same λ. This does not affect the argument above.
- Not settled here: which pairs (λ, ν) do give Lorentzian polynomials.

## Prior art

Searches for the arXiv number, the title and several phrasings of the content (web search, the project's lookup of public trackers and recent arXiv papers) found only the paper itself. GitHub issue search was only partly available because of rate limits. Zenodo, the Palomar registry and Semantic Scholar could not be reached.

## References

- C. X. T. Zhang, arXiv:2604.06615v2.
- P. Brändén, J. Huh, *Lorentzian polynomials*, Ann. of Math. 192 (2020), 821–891 (as cited in the paper).
- J. Huh, J. P. Matherne, K. Mészáros, A. St. Dizier, *Logarithmic concavity of Schur and related polynomials*, Trans. Amer. Math. Soc. 375 (2022), 4411–4427 (as cited in the paper).
