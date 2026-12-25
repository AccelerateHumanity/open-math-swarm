# Referee report: arXiv:2505.05239, conjecture after Theorem 4 (Della Fiore and Dalai)

**Verdict: no flaw found. The claimed proof holds (refuted = false).**

## Statement
I read the paper from the bulk copy (v3, text and PDF p. 10). The conjecture says that Theorem 4 (Corollary 3 beats eq. (4)) still holds for q >= 2k-3 and k >= 3.
- The PDF shows an underlined exponent in the denominator of the sum in Corollaries 2, 3 and 4. The paper's notation (p. 1) uses this for the falling factorial. So the summand is (q-1)^i / (q-2)^{\underline i}.
- This reading matches the paper's own data:
  - Corollary 1's example (q=7, k=4): R <= (1/3)δ2 - (3/5)δ4. This needs Σ = 6/5 + 36/20 = 3 and the coefficient 1.8/3 = 3/5.
  - Table I (k=3): 1/4, 1/3 and 31/63 for Corollary 3; 0.3691, 0.5 and 0.8334 for eq. (4). My code reproduces all of these.
- The brief's counterexample (k=10, q=17) uses pure powers and is therefore invalid. With the correct reading, L(17,10) = 0.024057 < KM(17,10) = 0.057690.
- The write-up's statement matches the paper's. It even proves more: every integer q, not only prime powers.

## Proof for q >= 50: every step re-derived
- **Step 0.** L = (q-1)/(q-1+qS) < 1/(1+S), which is equivalent to (q-1)S < qS. Correct.
- **Identity.** q^{\underline{j+1}}/q^{j+1} = (q-1)(q-2)^{\underline{j-1}}/q^j = (1-1/q)^j / T_{j-1}. Correct.
- **Monotonicity.** T_{i+1}/T_i = (q-1)/(q-2-i) >= 1. Every factor of the falling factorial is >= q-k+1 >= 1. The tail sum Σ_{i=j-1}^{k-2} T_i has k-j = m+1 terms, each >= T_{j-1}. So (★) suffices. Correct.
- **First factor.** (1-1/q)^j >= e^{-j/(q-1)} >= e^{-1/2}, since j <= k-2 <= (q-1)/2. Correct.
- **Second factor.** x/m = 1 + (q-k+1)/m with q-k+1 >= (q-1)/2. Correct.
- **h(m) >= h(1) for c >= 4.**
  - (1+c/2)^3 - (1+c)^2 = c(c^2-2c-4)/8. Correct.
  - Using log(1+y) >= 2y/(2+y), the numerator of h'(m) is c(m-1) - 2m, which is >= 0 when c >= 4 and m >= 2. Correct.
- **Final inequality.** 2e^{-1/2} log((q+1)/2) >= log q at q = 50: 3.9287 > 3.9120. The difference has derivative 1.213/(q+1) - 1/q > 0 for q > 4.7. Correct.
- **Step 2 (j = 0).** Σ >= k-1, and g(m') = m' log(q/m') is concave.
  - g(2) > log q for q > 4.
  - g((q+1)/2) >= 0.336(q+1) > log q.
  
  Correct.

## Finite range: recomputed independently
My script is referee/ref_check.py. It computes L as an exact rational and KM_j with mpmath at 60 digits. It covers every integer 3 <= q <= 400 and 3 <= k <= (q+3)/2.
- Result: 0 failures. The minimum of KM/L is 1.47628, at (q,k) = (3,3).
- This matches the author's figure. A margin of 47% far exceeds any rounding error, so this covers q < 50 without doubt.

## Caveats (not flaws)
- The Lean file still has two `sorry`s, as the author states.
- The finite range is verified by computer, not formally.

## Prior art
- cloud/prior.py: no hits.
  - GitHub keyword search hit its rate limit on 2 of the 4 phrasings.
  - Zenodo, Palomar and Semantic Scholar were blocked: NOT SEARCHED.
- WebSearch (2 queries, extracts only): it found only the paper and its precursor 2401.16288 (same conjecture, Theorem 2) and no later proof. arxiv.org pages were not opened directly.
- I know of no prior resolution. The authors themselves report numerical verification for k <= 100.
