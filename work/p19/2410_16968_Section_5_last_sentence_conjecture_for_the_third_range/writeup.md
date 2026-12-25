# The third range for random minimizers starts at order sigma^k, not sigma^k * k ln sigma

**Source.** S. Golan, A. M. Shur, *Expected Density of Random Minimizers*, arXiv:2410.16968v2, Section 5, last sentence.

**Verdict.** The conjecture is false: for every alphabet size sigma >= 2 and every constant C > 1. Lean 4 proof accepted
(`solution.lean`, checker id `own_arXiv_2410_16968_Section_5_last_senten_53eb486e`, axioms propext, Classical.choice, Quot.sound).

## Statement

Write N = sigma^k. DR(k,w) is the density of the minimizer with a uniformly random order on the k-mers. The paper says:

> it is necessary to describe the ranges of w = w(sigma,k) where the density is (2+o(1))/w; <= C/w for an absolute constant C > 2;
> <= C/sigma^k for an absolute constant C > 1. [...] Our conjecture for the third range is w = Omega(sigma^k * k ln sigma).

Reading: for a constant C > 1, DR(k,w) <= C/N holds (for large k) if and only if w = Omega(N ln N); sigma is a constant, as in the paper.
What fails is "only if": windows of length O(N) already suffice.
If the sentence were read only as "w = Omega(N ln N) is sufficient", it would not be refuted. On the contrary, the
Corollary below proves it, in stronger form. We do not think this is the intended reading, since the sentence describes a range and the
first two ranges are described by bounds of the same kind; but the wording is short, and this is the one point of interpretation.

## Theorem

For all sigma >= 2, k >= 1 and a, b >= 0, with w = a + k + b,

    N * DR(k,w) <= 1 + N/(w+1) + (1 + N/(a+1)) * N/(b+1).

**Corollary.** For every integer K >= 1, DR(k, 2KN + k) <= (1 + 3/K)/N. As DR is non-increasing in w (Lemma 10 of the paper) and k <= N,
DR(k,w) <= (1 + 3/K)/N for all w >= (2K+1)N.

*Proof.* Take a = b = KN. Then N/(w+1), N/(a+1), N/(b+1) are at most 1/K, and 1 + 1/K + (1+1/K)/K <= 1 + 3/K. QED

**Disproof.** Given C > 1, take K >= 3/(C-1) and w = 2KN + k. Then DR <= C/N for every k, but w <= (2K+1)N, which is not
Omega(N * k ln sigma). QED

## Proof of the theorem

Let v be a uniformly random word of length w+k, X_0,...,X_w its k-mers, t the number of distinct ones, and f the indicator of the event
that X_w differs from all of X_0,...,X_{w-1}. Lemmas 1 and 2 of the paper give DR(k,w) = E[1/t] + E[f/t].

**(1) P(X_i = X_j) = 1/N for i < j,** also when the two k-mers overlap. Reveal the letters from left to right. The equality says that
v[j+l] = v[i+l] for l = 0,...,k-1, and each letter v[j+l] is uniform and independent of all earlier ones, in particular of v[i+l].

**(2) E[1/t] <= 1/(w+1) + 1/N.** Let c_x be the number of i with X_i = x. The c_x sum to w+1 over t values of x, so by Cauchy-Schwarz
(w+1)^2 <= t * sum c_x^2 = t * #{(i,j) : X_i = X_j}. Hence 1/t <= #{(i,j) : X_i = X_j}/(w+1)^2. By (1) the expected number of
such pairs is (w+1) + w(w+1)/N <= (w+1) + (w+1)^2/N.

**(3) P(f = 1) <= N/(w+1).** Let f_i indicate that X_i differs from all X_j with j < i. Exactly t of the f_i are 1, so
sum_{i=0..w} E f_i = E t <= N. If X_w is new among all previous k-mers, it is new among the previous i ones; by stationarity
E f_w <= E f_i for each i <= w. So (w+1) E f_w <= N.

**(4) E[f/t] <= (1/(a+1) + 1/N) * N/(b+1) for w = a+k+b.** Let t' be the number of distinct k-mers among X_0,...,X_a, and f' the indicator
that X_w differs from X_{a+k},...,X_{w-1}. Then t >= t' and f <= f'. Now t' depends on the first a+k letters and f' on the last b+k
letters; the word has a+k+b+k letters, so t' and f' are independent. Apply (2) to t' (with a for w) and (3) to f' (with b for w).

Adding (2) and (4) and multiplying by N gives the theorem. QED

## A consequence for the first range

The paper calls the known first range w = O(sigma^{k/3-eps}) "a big underestimate". The same estimates show that every w = w(k) -> infinity
with w = o(sigma^k) belongs to it:

    (2 - w/N)/(w+1) <= DR(k,w) <= 2/(w+1) + 2/N.

Upper bound: E[f/t] <= E[1/t] and (2). Lower bound: t <= w+1 always, and P(f=1) >= 1 - w/N by (1) and the union bound.
In the other direction DR >= 1/N shows that the first range contains no w >= (2+eps)N. What happens for w = aN with
0 < a <= 2 is not settled here. (This section is proved here but is not part of the Lean file.)

## What the Lean file contains

`density` is defined from first principles, as the limit over n of the expected fraction of positions chosen in some window of a uniformly
random word of length n; `DR` averages it over all (sigma^k)! orders. `density_eq` proves that the limit exists and equals the fraction of
gamechangers, `DR_le` is the theorem, `DR_linear` the first part of the corollary, `not_thirdRange` the failure for every sigma >= 2 and
every C > 1, and `solution` the negation of the conjecture.

## Numerical checks

`check.py` verifies in exact arithmetic (1), the inequalities (2), (3), (4), the theorem for every split, and the first-range bounds, for
(sigma,k) = (2,2), (2,3), (2,4), (3,2), (3,3), (4,2) with small w, and compares Lemmas 1 and 2 with an average over all 24 orders for
sigma = k = 2. All assertions pass.

`simulate.cpp` estimates N * DR(k, aN) for sigma = 2 (standard error in brackets):

| a | k = 8 | k = 12 | coth(a/2) |
|---|---|---|---|
| 0.5 | 4.046 (0.023) | 4.077 (0.023) | 4.083 |
| 1 | 2.171 (0.014) | 2.165 (0.014) | 2.164 |
| 2 | 1.294 (0.007) | 1.319 (0.007) | 1.313 |
| 3 | 1.102 (0.004) | 1.105 (0.004) | 1.105 |
| 4 | 1.036 (0.002) | 1.035 (0.002) | 1.037 |
| 6 | 1.005 (0.001) | 1.005 (0.001) | 1.005 |

This agrees with the heuristic that a window of aN k-mers misses a fraction e^{-a} of all k-mers, which suggests
N * DR(k, aN) -> coth(a/2) as k -> infinity for fixed a. **We have not proved this limit**, and nothing above uses it.

## What remains uncertain

- The reading of "the third range is w = Omega(...)", discussed above.
- Prior art. The paper itself was read. Web searches found no resolution; a page of Emergent Mind (seen only as a search extract) lists the
  question as open. Shur, *On Minimizers of Minimum Density* (arXiv:2506.05277), and Shur, Tziony et al., *10-Minimizers* (WABI 2026), were
  seen only as extracts. In facebookresearch/atlas-lean the page on this paper and the pages on random mod-minimizer density were read; they
  restate published results and do not treat this range. Some GitHub queries were refused by rate limits, and Zenodo, the Palomar registry
  and citation lookups could not be reached.

## References

- S. Golan, A. M. Shur, Expected Density of Random Minimizers, arXiv:2410.16968.
- H. Zheng, C. Kingsford, G. Marcais, Improved design and analysis of practical minimizers, Bioinformatics 36 (2020) (reference [22] of the paper; cited through it, not read).
