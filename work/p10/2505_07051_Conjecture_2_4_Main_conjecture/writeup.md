# Mean value of the remainder of the summed abundancy index (arXiv:2505.07051, Conjecture 2.4)

**Source.** S. Starr, *Some Observations about the "Generalized Abundancy Index"*, arXiv:2505.07051v2, Conjecture 2.4 ("Main conjecture").

**Statement.** With B(2,n) = sigma(n), the sum of the divisors of n, and

    d(M) = sum_{n=1}^{M} sigma(n)/n - zeta(2) M + (1/2) ln M,

    lim_{N->oo} (1/N) sum_{M=1}^{N} d(M) = -mu,   mu = gamma/2 + ln(24 zeta(2))/4 - zeta(2)/2 = 0.385079332...

(The paper uses the letter N for both summation variables.)

**Verdict.** True. A complete elementary proof is below, and it is formalized in `solution.lean`, which our checker
accepted (id `own_arXiv_2505_07051_Conjecture_2_4_1ff19fcf`, axioms propext, Classical.choice, Quot.sound only).

**Novelty, stated carefully.** We found no published proof of the conjecture as such. However:

- it follows quickly, by partial summation and Stirling's formula, from Theorem 1.1 of Bordelles and Daval
  (arXiv:2607.01956, July 2026), which does not mention the conjecture;
- the function d is the classical error term E_{-1} studied by Walfisz, Petermann, MacLeod and others, and its mean
  value may well be in that older literature; we could not open those papers;
- Abdesselam's *Proof of a conjecture by Starr...* (arXiv:2506.06894) proves Conjecture 2.3 of the same paper, not 2.4.

## Proof

24 zeta(2) = 4 pi^2 = (2 pi)^2, so mu = (gamma + ln(2 pi) - zeta(2))/2.

Write {x} for the fractional part, T(N) = sum_{n<=N} sigma(n)/n, S(N) = sum_{M<=N} T(M), and
G(t) = {1/t}(1 - {1/t}) for t > 0, so 0 <= G <= 1.

**Step 1 (exact identity).** Since sigma(n)/n = sum_{k|n} 1/k, we have T(M) = sum_{k<=M} floor(M/k)/k, and

    S(N) = sum_{n<=N} (N+1-n) sigma(n)/n = sum_{k<=N} (1/k) sum_{j<=N/k} (N+1-kj)
         = sum_{k<=N} [ q(N+1)/k - q(q+1)/2 ],   q = floor(N/k).

With x = N/k and q = x - {x}: xq - q^2/2 = x^2/2 - {x}^2/2 and -q/2 = -x/2 + {x}/2. Hence

    S(N) = (N^2/2) sum_{k<=N} 1/k^2 - (N/2) sum_{k<=N} 1/k + (1/2) sum_{k<=N} G(k/N) + T(N).      (1)

**Step 2 (limits).** As N -> oo:

- (a) N ( sum_{k<=N} 1/k^2 - zeta(2) ) -> -1, because 1/(N+1) <= sum_{k>N} 1/k^2 <= 1/N.
- (b) sum_{k<=N} 1/k - ln N -> gamma.
- (c) T(N)/N -> zeta(2), because x - 1 <= floor(x) <= x gives
  sum_{k<=N} 1/k^2 - (1/N) sum_{k<=N} 1/k <= T(N)/N <= sum_{k<=N} 1/k^2.
- (d) (ln N!)/N - ln N -> -1 (Stirling).
- (e) (1/N) sum_{k<=N} G(k/N) -> int_0^1 G = 2 - ln(2 pi).

*Proof of (e).* The left side equals int_0^1 G(ceil(Nt)/N) dt. The function u -> {u}(1-{u}) is continuous on R, since
u(1-u) takes the same value at 0 and 1, so G is continuous at every t > 0. As ceil(Nt)/N -> t and 0 <= G <= 1,
dominated convergence gives the limit int_0^1 G.

For the value, on (1/(m+1), 1/m) we have G(t) = (1/t - m)(m+1-1/t) = -1/t^2 + (2m+1)/t - m(m+1), whose integral
is -2 + (2m+1) ln((m+1)/m). Summing over m = 1..K,

    int_{1/(K+1)}^1 G = -2K + (2K+1) ln(K+1) - 2 ln K!.

Put n = K+1 and ln n! = n ln n - n + (1/2) ln(2n) + l_n, where l_n -> (1/2) ln pi. The right side is exactly
2 - ln 2 - 2 l_n, which tends to 2 - ln(2 pi). The omitted part int_0^{1/(K+1)} G is at most 1/(K+1). QED (e)

**Step 3 (assembly).** Since sum_{M<=N} M = N(N+1)/2 and sum_{M<=N} ln M = ln N!, dividing (1) by N gives

    (1/N) sum_{M<=N} d(M) = (N/2)( sum_{k<=N} 1/k^2 - zeta(2) ) - zeta(2)/2 - (1/2)( sum_{k<=N} 1/k - ln N )
                            + (1/(2N)) sum_{k<=N} G(k/N) + T(N)/N + (1/2)( (ln N!)/N - ln N ).

By (a)-(e) this tends to

    -1/2 - zeta(2)/2 - gamma/2 + 1 - ln(2 pi)/2 + zeta(2) - 1/2 = -(gamma + ln(2 pi) - zeta(2))/2 = -mu.   QED

## Checks

`check.py` verifies (1) in exact rational arithmetic for N <= 120, and computes the average in floating point:

| N | average of d | (1/N) sum G(k/N) |
|---|---|---|
| 10^4 | -0.38535828 | 0.16188897 |
| 10^5 | -0.38509852 | 0.16213298 |
| 10^6 | -0.38508487 | 0.16211709 |
| 10^7 | -0.38507912 | 0.16212249 |
| predicted limit | -0.38507933 | 0.16212293 |

The value at 10^6 agrees with the paper's -0.385084873.

## What remains uncertain

The mathematics is settled. The open question is priority: Zenodo, Semantic Scholar and the Palomar registry could not
be reached, some GitHub searches were rate-limited, and the classical papers were not read.

## References

- S. Starr, arXiv:2505.07051.
- O. Bordelles, F. Daval, *On a Smoothed Walfisz Divisor Problem*, arXiv:2607.01956 (Theorem 1.1 read; its proof not checked, and not used here).
- A. Abdesselam, arXiv:2506.06894 (introduction read).
- Not read: Y.-F. S. Petermann, *An Omega-theorem for an error term related to the sum-of-divisors function*, Monatsh. Math.; R. A. MacLeod, *Fractional part sums and divisor functions*, J. Number Theory 14 (1982), 185-227; A. Walfisz, *Weylsche Exponentialsummen in der neueren Zahlentheorie*, 1963.
