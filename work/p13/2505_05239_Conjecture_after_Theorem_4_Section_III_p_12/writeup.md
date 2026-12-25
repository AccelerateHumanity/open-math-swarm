# Conjecture after Theorem 4 of arXiv:2505.05239 (Della Fiore, Dalai): it holds. Proof by hand for q ≥ 50 plus a rigorous computer check for q < 50

## Source
S. Della Fiore, M. Dalai, *Bounds on k-hash distances and rates of linear codes*, arXiv:2505.05239 (v3), Section III, p. 12, the conjecture after Theorem 4. The same conjecture appears in the precursor arXiv:2401.16288.

## Correcting the brief: the scout's counterexample comes from misreading eq. (21)
The brief proposed the counterexample k = 10, q = 17 and reported failures for every k ≥ 10. **That claim is wrong.** It comes from misreading the sum in Corollary 3, eq. (21). In the PDF (pp. 9–10) the denominator of the sum carries an underlined exponent. The paper's own notation (p. 1) uses this for the falling factorial:

  L(q,k) = ( 1 + q/(q-1) · Σ_{i=1}^{k-2} (q-1)^i / (q-2)^{\underline i} )^{-1},  with (q-2)^{\underline i} = (q-2)(q-3)…(q-1-i).

So the numerator is an ordinary power and the denominator is a falling factorial. Two checks confirm this reading:
* Iterating Lemma 3, d_{s+1} ≤ (q-s)/(q-1)·d_s − (m−s) for s = 2, …, k−1, gives the factor ∏(q−s)/(q−1) = (q−2)^{\underline{k-2}}/(q−1)^{k−2}. This is exactly Theorem 3, eq. (20).
* The paper's example for q = 7, k = 4 says "R ≤ (1/3)δ₂ − …". This requires Σ = 6/5 + 36/(5·4) = 3. Under the scout's reading (pure powers) Σ = 6/5 + 36/25 = 2.64, which does not match.

With the correct reading, L(17,10) = 0.02406 < KM(17,10) = 0.05769. The two misreadings, (q−1)^i/(q−2)^i and (q−1)^{\underline i}/(q−2)^{\underline i}, do fail for every k ≥ 9 near q = 2k−3 (scan.py). Neither is the paper's formula.

The Körner–Marton bound (4) as a rate is KM(q,k) = min_{0≤j≤k−2} q^{\underline{j+1}}/q^{j+1} · log_q((q−j)/(k−j−1)).

## Exact statement
For all integers k ≥ 3 and all prime powers q ≥ 2k−3, L(q,k) < KM(q,k).

## Verdict
**The conjecture holds** (claimed_proof). It holds even for every integer q ≥ 2k−3, not only prime powers. The proof has two parts:
1. a proof by hand for q ≥ 50;
2. a rigorous computer check for 3 ≤ q ≤ 200, which covers q < 50.

### Notation
Fix k ≥ 3 and q ≥ 2k−3. Then k ≤ (q+3)/2 and q−k+1 ≥ (q−1)/2.

For 0 ≤ i ≤ k−2 put T_i = (q−1)^i/(q−2)^{\underline i}, so T_0 = 1. Every factor q−1−i of the denominator is at least q−k+1 ≥ 1, so T_i > 0. Also T_{i+1}/T_i = (q−1)/(q−2−i) ≥ 1, so T_i ≥ 1 for all i.

Put S = Σ_{i=1}^{k−2} T_i and Σ = 1 + S.

### Step 0
L = (q−1)/((q−1)+qS). Since S > 0, (q−1) + qS > (q−1)(1+S). Hence **L < 1/Σ**.

### Step 1 (j ≥ 1)
Put x = q−j and m = k−1−j ∈ [1, k−2].

From q^{\underline{j+1}} = q(q−1)(q−2)^{\underline{j−1}} we get q^{\underline{j+1}}/q^{j+1} = (1−1/q)^j / T_{j−1}.

Because the T_i do not decrease, Σ ≥ Σ_{i=j−1}^{k−2} T_i ≥ (m+1)T_{j−1}. By Step 0 it therefore suffices to show

  (1−1/q)^j · (m+1) · log(x/m) ≥ log q.  (★)

We bound each factor of (★):
* Since log(1−1/q) ≥ −1/(q−1) and j ≤ k−2 ≤ (q−1)/2, we get (1−1/q)^j ≥ e^{−1/2}.
* x/m = 1 + (q−k+1)/m ≥ 1 + c/m, where c = (q−1)/2.

Let h(m) = (m+1)·log(1+c/m). For integers m ≥ 1 and c ≥ 4 we have h(m) ≥ h(1):
* h(2) ≥ h(1) is equivalent to (1+c/2)^3 ≥ (1+c)^2. The difference is c(c²−2c−4)/8 ≥ 0 for c ≥ 1+√5.
* For m ≥ 2, use log(1+y) ≥ 2y/(2+y). This gives h′(m) ≥ c[c(m−1) − 2m]/((2m+c)m(m+c)) ≥ 0, because c ≥ 4 ≥ 2m/(m−1).

So (★) follows from 2e^{−1/2}·log((q+1)/2) ≥ log q. This holds for q ≥ 50:
* At q = 50: 1.2130 × 3.2387 = 3.9285 > 3.9120 = log 50.
* The difference 2e^{−1/2}·log((q+1)/2) − log q has derivative 1.213/(q+1) − 1/q, which is positive for q ≥ 5, so the inequality persists for all q ≥ 50.

### Step 2 (j = 0)
KM_0 = log(q/(k−1))/log q. Since every T_i ≥ 1, Σ ≥ k−1, so it suffices to show g(m′) = m′·log(q/m′) ≥ log q for m′ = k−1 ∈ [2, (q+1)/2].

The function g is concave, so its minimum is at an endpoint:
* g(2) = 2·log(q/2) > log q for q > 4.
* g((q+1)/2) ≥ ((q+1)/2)·log(100/51) ≥ 0.33(q+1) > log q for q ≥ 50.

Together, Steps 0–2 prove L(q,k) < KM_j(q,k) for every j, and hence L < KM, for all q ≥ 50.

### Step 3 (q < 50): verify_exact.py
For every integer 3 ≤ q ≤ 200 and every 3 ≤ k ≤ (q+3)/2 the script checks L < KM_j for all j:
* L is computed as an exact rational.
* Each logarithm is enclosed rigorously. It uses argument reduction by powers of 2 and the atanh series, with an explicit tail bound and outward rounding to multiples of 2^−120. The script compares a lower bound for log((q−j)/(k−j−1)) divided by an upper bound for log q.

Result: no failures (verify_exact_200.txt). The smallest ratio (KM lower bound)/L is 1.476, at q = k = 3.

Float sanity checks (check_lemmas.py, q < 400) confirm each step of the reduction: L < 1/Σ, the identity for q^{\underline{j+1}}/q^{j+1}, Σ ≥ (m+1)T_{j−1}, (★) for q ≥ 50, and the j = 0 inequality. For k up to 2000 at q = 2k−3 the ratio KM/L stays about 2.2.

## Lean (accepted, id own_arXiv_2505_05239_Conjecture_after_Theor_a07999e5)
`solution.lean` proves `Statement` with no sorry and only the standard axioms. The formal proof uses a sharper, uniform hand argument that covers **every** integer q >= 2k-3, k >= 3, so the finite computer check of Step 3 is no longer needed.

Uniform argument (T_i, S, Σ = Σ_{i=0}^{k-2} T_i as above, r = (q-1)/q):
* (A) 1/L = 1 + (q/(q-1))S > 1 + S = Σ (S > 0).
* (B) j = t+1 >= 1, m = k-2-t >= 1. q^{\underline{t+2}}/q^{t+2} = r^{t+1}/T_t and Σ >= T_t + m T_{t+1}, with T_{t+1} = T_t F, F = (q-1)/(q-2-t). So KM_j/L > r^{t+1}(1 + mF) ℓ, ℓ = log_q((q-j)/m). Bernoulli gives r^{t+1} >= s := 1-(t+1)/q, and s > 1/2 (since 2(t+1) <= 2k-4 < q), sF >= 1 (equivalent to t+1 >= 0). Hence KM_j/L > (m+s) ℓ.
  - If q > k, put c = q-k+1 >= 2; then c >= m, q <= 2c+1 and (q-j)/m = (c+m)/m. Lemma: ((c+m)/m)^{2m+1} >= (2c+1)^2 (m = 1: c(c^2-c-1) >= 0; m >= 2: with y = c/m >= 1, (1+y)^m >= 1+my+m(m-1)/2 y^2 >= 1+3c/2, and 2(1+3c/2)^2 >= (1+2c)^2). So (2m+1)ℓ >= 2, i.e. (m+1/2)ℓ >= 1.
  - If q = k, then q = k = 3, j = 1, m = 1, s = 2/3: (5/3) log_3 2 >= 1 since 2^5 >= 3^3.
* (C) j = 0: Σ >= 1 + (k-2)T_1 >= k-1 and KM_0 = log_q(q/(k-1)). With n = k-1, q >= 2n-1: (q/n)^n >= q except for (q,k) = (3,3), (5,4) (n = 2: q >= 4; n = 3: q >= 6; n >= 4: q/n >= 7/4 and (7/4)^{n-1} >= n). The two exceptions: Σ >= 3 and (3/2)^3 >= 3; Σ >= 11/3 and (5/3)^11 >= 5^3.

## Uncertainty
* The whole statement (all k >= 3, all prime powers, indeed all integers q >= 2k-3) is now machine-checked in Lean; the earlier q >= 50 / computer-check route is superseded.
* Prior art: the WebSearch found only the paper and its precursor, with no proof since. The cloud/prior.py lookup did not complete in this run (it was killed or timed out). The brief reports that it found no hit.
* Not opened (blocked): arxiv.org web pages (the paper was read from the bulk copy), Semantic Scholar, Zenodo.

## Files
scan.py (the three readings), verify_exact.py and its outputs verify_exact_60.txt and verify_exact_200.txt, check_lemmas.py and its output check_lemmas.txt, draft.lean.
