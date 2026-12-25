# Conjecture 5.3 of arXiv:2603.29973 is false as printed (the constant 1456)

**Source.** Zhi-Wei Sun, *Various conjectural series identities*, arXiv:2603.29973v3, Conjecture 5.3, equation (5.3) (dated 2026-04-10). Checked on the page image of the PDF, not only in extracted text.

**Statement.** For x > -1/3 let

    g3(x) = (27x^2+18x+2) Γ(3x+1)^2 / ( (2x+1) 729^x Γ(x+1)^4 Γ(2x+1) ).

Then Σ g3'(k) = 0, Σ g3''(k) = -12√3 π and Σ g3'''(k) = 1456 L_{-3}(2), sums over k ≥ 0, where L_{-3}(2) = Σ_{n≥1} (-3/n)/n² = Σ_{n≥1} (n/3)/n².

**Verdict.** False as printed, because of the third identity: every partial sum of Σ g3'''(k) with at least 3 terms exceeds 1138, while 1456 L_{-3}(2) < 1137.9. A Lean 4 proof is in `solution.lean` (accepted by our checker, id `own_arXiv_2603_29973_Conjecture_5_3_b466883c`, axioms propext, Classical.choice, Quot.sound).

**What this does and does not mean.** Numerically the third sum equals 1458 L_{-3}(2) to about 78 digits (1458 = 2·3^6), and the first two identities hold to the same accuracy. So 1456 is almost certainly a slip for 1458, and the conjecture with 1458 is untouched. We do not prove the corrected identity, nor the first two.

## Proof

Write g3 = q h with q(x) = (27x²+18x+2)/(2x+1) = 27x/2 + 9/4 - 1/(4(2x+1)) and h(x) = Γ(3x+1)²/(729^x Γ(x+1)^4 Γ(2x+1)). Only x > -1/6 is needed.

**1. Values at 0.** For x > -1/2, Euler's limit formula gives log Γ(1+x) = -γx + Σ_{n≥1} (x/n - log(1+x/n)), and the series may be differentiated term by term three times. In log h the γ terms cancel (6-4-2 = 0), so with ℓ = 6 log 3 the first three derivatives of log h at 0 are -ℓ, 10ζ(2), -84ζ(3). Hence

    h(0) = 1,  h'(0) = -ℓ,  h''(0) = ℓ² + 10ζ(2),  h'''(0) = -(ℓ³ + 30 ℓ ζ(2) + 84 ζ(3)).

From known bounds for log 3 and π, and 1.197 ≤ ζ(3) ≤ 1.2022 (ten terms, and the tail bound Σ_{m>N} 1/m³ ≤ 1/(2N(N+1))):

    -6.59168 ≤ h'(0) ≤ -6.59167,  59.899 ≤ h''(0) ≤ 59.901,  -712.71 ≤ h'''(0) ≤ -712.2.

**2. Recurrence.** Γ(s+1) = sΓ(s) gives h(x+1) = ρ(x) h(x) with

    ρ(x) = (3x+1)²(3x+2)² / (162 (x+1)³ (2x+1))
         = 1/4 + 1/(324(2x+1)) - 61/(162(x+1)) + 14/(81(x+1)²) - 2/(81(x+1)³).

Differentiating this identity up to three times gives h^{(j)}(k+1) from h^{(i)}(k), i ≤ j, with rational coefficients. Using it for k = 0, 1, 2 with the intervals of step 1:

    g3'''(0) + g3'''(1) + g3'''(2) ≥ 1139   (true value 1139.2139...),
    |h|, |h'|, |h''|, |h'''| at 3 are at most 0.01, 0.02, 0.04, 0.08 times 3^{-3}.

**3. Tail.** For k ≥ 3: |ρ| ≤ 1/4, |ρ'| ≤ 0.03, |ρ''| ≤ 0.013, |ρ'''| ≤ 0.01. The bounds 0.01, 0.02, 0.04, 0.08 times 3^{-k} therefore pass from k to k+1:

    0.01/4 ≤ 0.01/3
    0.02/4 + 0.03·0.01 = 0.0053 ≤ 0.02/3
    0.04/4 + 2·0.03·0.02 + 0.013·0.01 = 0.01133 ≤ 0.04/3
    0.08/4 + 3·0.03·0.04 + 3·0.013·0.02 + 0.01·0.01 = 0.02448 ≤ 0.08/3.

With g3''' = q h''' + 3q'h'' + 3q''h' + q'''h and, for k = n+3, |q| ≤ 13.5n+42.75, |q'| ≤ 13.6, |q''| ≤ 0.01, |q'''| ≤ 0.01, this gives g3'''(n+3) ≥ -(1.08n+5.5) 3^{-(n+3)}. By induction on n,

    Σ_{k<n+3} g3'''(k) ≥ 1138 + (2n+10) 3^{-(n+3)} > 1138.

**4. The right side.** Pair the terms 3j+1 and 3j+2. For j ≥ 1, 1/(3j+1)² - 1/(3j+2)² ≤ 1/(27j²) - 1/(27(j+1)²), because (3j+1)(3j+2) ≥ 9j(j+1). Six pairs plus this telescoping tail give L_{-3}(2) ≤ 0.7815, so 1456 L_{-3}(2) ≤ 1137.864 < 1138.

So the partial sums of Σ g3'''(k) cannot converge to 1456 L_{-3}(2). ∎

## The Lean statement

`Statement` is the conjunction of the three identities, each as convergence of the partial sums Σ_{k<N} (`Tendsto`), with Mathlib's `Real.Gamma`, `deriv` and `iteratedDeriv`. The proof refutes the third part, so it does not depend on reading the sum as absolutely convergent. L_{-3}(2) is defined with the Jacobi symbol (n/3), which equals the Kronecker symbol (-3/n) for n ≥ 1; the paper itself uses this form.

## Numerical check

`numerics.py` (mpmath, 90 digits, not rigorous): third sum 1139.138918003077..., 1456 L_{-3}(2) = 1137.576313177284..., and the third sum minus 1458 L_{-3}(2) is about 3·10^{-79}. The terms decay like 4^{-k} (the ratio 4/27 in our catalogue note was wrong; this affects nothing else).

## Prior art and what was not checked

- Q.-H. Hou and Z.-W. Sun, *Evaluations of some series via the WZ method*, arXiv:2604.15172, arXiv:2607.27229 (Section 4 of the source) and arXiv:2607.15303: text searched for this series and its constants, not found.
- The public repository open-math-agents treats Conjecture 2.1 of the paper (the files we opened); its file list shows nothing for 5.3. Pull requests on formal-conjectures that name the paper concern, by their titles, Section 3 and the trinomial series for 1/π.
- Web searches found no correction or proof. Zenodo, the Palomar registry and Semantic Scholar could not be reached, and part of the GitHub search was cut off by rate limits.
- We read version 3 only and do not know whether a later version corrects the constant.
