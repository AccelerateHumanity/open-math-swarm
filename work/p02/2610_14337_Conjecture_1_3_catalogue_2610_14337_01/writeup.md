# arXiv:2610.14337, Conjecture 1.3: a partial result

**Source.** S. Feng, *Variance Bounds for Minimum Perfect Matching Problem by Random Walk on Multinomial Distribution*, arXiv:2610.14337v2 (Nov 2026), Conjecture 1.3.

## Statement
Let n be even and positive, d >= 2, and let X_1,...,X_n be i.i.d. uniform in [0,1]^d with Euclidean distance. Let H_n be the minimum total length of a perfect matching of the points. The conjecture says there is a universal constant C such that

    Var(H_n) <= C n^{1-2/d}   for all such n, d.

**Known.** Theorem 1.2 of the paper gives Var(H_n) <= C_0 d n^{1-2/d}, with C_0 universal. The scout's brief describes this correctly.

## Verdict: partial
**Proved.** For all even n and all d >= 1,

    Var(H_n) <= n / pi^2.                                                    (*)

Corollaries:

1. For every A >= 1, Var(H_n) <= (A^2/pi^2) n^{1-2/d} whenever n <= A^d. So the conjecture holds uniformly in the regime d >= c log n, with constant e^{2/c}/pi^2.
2. Combining (*) with Theorem 1.2 gives
   Var(H_n) <= max(C_0, 1/pi^2) * min(d, n^{2/d}) * n^{1-2/d}.

3. A counterexample to the constant A needs d > A/C_0 and n > (pi^2 A)^{d/2}.
4. Reduction: the conjecture follows from the one-point exchange estimate (E1) below, which is not proved.

The full conjecture, for 2 <= d << log n, remains **open**.

## Proof of (*)
1. **H_n is Lipschitz in each point.** Take two configurations X and X'. For any fixed matching P, each index lies in exactly one pair. So the costs of P under X and X' differ by at most sum_i |X_i - X'_i|. Taking the minimum over P gives
   |H_n(X) - H_n(X')| <= sum_i |X_i - X'_i|.
   So H_n is Lipschitz on [0,1]^{dn}. By Rademacher's theorem it is differentiable almost everywhere. At a point of differentiability, let g_i in R^d be the block of the gradient for X_i. Moving only X_i by u changes H_n by at most |u|, so |g_i . u| <= |u| for every u, hence |g_i| <= 1. Therefore |grad H_n|^2 = sum_i |g_i|^2 <= n almost everywhere.
2. **Poincare inequality on the cube.** In one dimension, an absolutely continuous f on [0,1] satisfies Var(f) <= pi^{-2} int f'^2 (Wirtinger; the first nonzero Neumann eigenvalue is pi^2). The variance of a function of independent coordinates is subadditive: Var f <= sum_j E[Var_j f], where Var_j is the variance in coordinate j with the others fixed (Efron-Stein). Restricted to almost every coordinate line, a Lipschitz f is absolutely continuous, with derivative equal to the partial derivative almost everywhere (Fubini). So Var f <= pi^{-2} E|grad f|^2 on [0,1]^m with the uniform measure.
3. Combining steps 1 and 2 with m = dn gives Var(H_n) <= n/pi^2.

**Corollary 1.** If n <= A^d then n^{2/d} <= A^2, so n = n^{2/d} n^{1-2/d} <= A^2 n^{1-2/d}.

**Corollary 2.** Var <= min(n/pi^2, C_0 d n^{1-2/d}) = n^{1-2/d} min(n^{2/d}/pi^2, C_0 d).

## Where the full conjecture is stuck (not proved)
In the paper's proof the factor d enters in two places:
- Lemma 3.1, E Var(H_n | K) <= n l^2/2 with l^2 ~ d s^2.
- The pair moves in Lemma 2.2, where |H' - H| <= d(x1,x2) + d(y1,y2) has mean square of order d s^2.

The first can be repaired. Given the cell counts, the points are independent and uniform in cubes of side s. Step 2 above, rescaled to a cube of side s, gives E Var(H_n | K) <= n s^2/pi^2. This has no factor d.

The local moves can also be made to cost exactly s (or 3s along the Hamiltonian path of G^3) by coupling with a translation.

The pair moves are the remaining obstacle. One would need |g(k - 2e_a + 2e_b) - g(k)| = O(s), where g(k) = E[H_n | K = k]. This is a difference of *means*: the marginal cost of adding a pair in cell b minus that in cell a, against slightly different backgrounds. The Jensen step in Lemma 2.2 discards this cancellation. I found no rigorous argument for it.

## Second pass (search for a refutation, and a reduction)

Notation: s = n^{-1/d}; H(S) is the minimum matching cost of a finite point set S of even size.

### Where a counterexample could live (rigorous)
Suppose Var(H_n) > A n^{1-2/d} for some n, d. By Theorem 1.2, d > A/C_0. By (*), n^{2/d} > pi^2 A, i.e. n > (pi^2 A)^{d/2}.
So a refutation needs d -> infinity together with n growing faster than every exponential in d. No finite computation can refute the statement, and for A = 1 the simulation must already have n > pi^d to be outside the range covered by (*).
There is also nothing to exploit in degenerate cases: n = 2, or d large for fixed n, is covered by (*).

### Reduction to a one-point exchange estimate (rigorous)
**Proposition.** Let n be even, let Y be n-1 i.i.d. uniform points and x, x' two more, all independent. Put
B_1(n,d) = E[ Var( H(Y u {x}) | Y ) ] = (1/2) E |H(Y u {x}) - H(Y u {x'})|^2. Then Var(H_n) <= n B_1(n,d).
Likewise, with Y of n-2 points and independent pairs, B_2(n,d) = E[ Var( H(Y u {x_1,x_2}) | Y ) ] satisfies Var(H_n) <= (n/2) B_2(n,d).

*Proof.* Efron-Stein: for independent blocks Z_1,...,Z_m, Var f(Z) <= sum_j E Var(f | Z_i, i != j). Take the n single points as blocks, respectively the n/2 pairs {X_{2j-1}, X_{2j}}. By exchangeability all terms are equal. QED

So Conjecture 1.3 follows from

    (E1)  E |H(Y u {x}) - H(Y u {x'})|^2 <= C n^{-2/d}   for all even n, d >= 2,

or from the same estimate for exchanging a random pair. This needs no Markov chain, cells or parity argument. (E1) is a sufficient condition; it is not shown to be necessary, and it is **not proved** here.

**Only the variation between cells matters.** Fix Y and put D(x) = H(Y u {x}). D is 1-Lipschitz. Split the cube into N^d subcubes of side a = 1/N, with N = ceil(1/s), so a <= s. The law of total variance in x, and the Poincare inequality in each subcube, give
Var_x D(x) <= a^2/pi^2 + Var_Q( mean of D over Q ), with Q a uniform random subcube.
So (E1) is equivalent to: the cell means of D have variance O(s^2) on average over Y.

### Numerical test of (E1) (`sim2.py`, `sim3.py`)
Matchings are computed by the blossom algorithm (pymatching) on the graph of the 15 nearest neighbours. Checks: with 20 neighbours the cost agreed with the exact networkx value up to rounding in 24 instances (n = 100, d = 2, 4, 8); in two instances with n = 1000 the values for 20 and 40 neighbours agreed, while 10 neighbours was up to 0.02% too large. The case of 15 neighbours was not itself compared with exact values, so the table is evidence, not certified computation. 1000 samples for n = 200, 400 for n = 2000; standard errors of B_1, B_2 are 5-8%.

| n | d | n/pi^d | Var(H_n)/(n s^2) | B_1/s^2 | B_2/s^2 |
|---|---|---|---|---|---|
| 200 | 2 | 20 | 0.021 | 0.236 | 0.390 |
| 200 | 3 | 6.5 | 0.016 | 0.089 | 0.158 |
| 200 | 4 | 2.1 | 0.016 | 0.056 | 0.117 |
| 200 | 6 | 0.21 | 0.015 | 0.043 | 0.089 |
| 200 | 8 | 0.02 | 0.013 | 0.035 | 0.067 |
| 200 | 12 | 2e-4 | 0.013 | 0.028 | 0.056 |
| 200 | 16 | 2e-6 | 0.013 | 0.026 | 0.051 |
| 200 | 24 | 2e-10 | 0.012 | 0.022 | 0.042 |
| 2000 | 2 | 200 | 0.018 | 0.229 | 0.394 |
| 2000 | 3 | 65 | 0.013 | 0.077 | 0.148 |
| 2000 | 4 | 21 | 0.013 | 0.053 | 0.098 |
| 2000 | 5 | 6.5 | 0.011 | 0.039 | 0.076 |
| 2000 | 6 | 2.1 | 0.010 | 0.029 | 0.062 |
| 2000 | 8 | 0.21 | 0.011 | 0.026 | 0.050 |

(The run n = 2000, d = 12 hit the time limit and gave no data.)
B_1/s^2 does not grow with n and decreases with d. This supports (E1), hence the conjecture. Only the rows with n/pi^d > 1 lie outside the range already covered by (*) with constant 1, so the numerical evidence concerns d <= 6 only.

### An approach that does not suffice (heuristic remark)
Adding points at x, x' can be paid for by an alternating path. Write r ~ sqrt(d/(2 pi e)) s for the typical nearest-neighbour distance. One may allow hops of length up to r(1 + c/d), so each point has about e^c possible hops, and bound every matched edge below by about r. A J-hop path then costs about r + J c r/d. If nothing is assumed about how the optimal matching sits among the points, the e^{cJ} paths must cover about J^{d/2} positions, which forces cJ of order d log J, and the bound is no better than r ~ sqrt(d) s. A proof of (E1) along these lines must therefore use cancellation between hop lengths and matched edge lengths.

## Numerical evidence from the first pass (`sim.py`, exact minimum matchings via networkx)
The table shows Var(H_n) / n^{1-2/d}, from 300 samples for n = 16 and 120 samples for n = 64:

| n \ d | 2 | 4 | 8 | 16 | 32 | 64 |
|---|---|---|---|---|---|---|
| 16 | 0.042 | 0.029 | 0.021 | 0.015 | 0.016 | 0.011 |
| 64 | 0.021 | 0.018 | 0.014 | 0.013 | 0.013 | 0.014 |

The ratio does not grow with d. This is consistent with the conjecture and also with the heuristic that the variance is about n^{1-2/d}/d. These sizes are small and cannot distinguish the regimes.

## Lean
`draft.lean` holds a faithful formal statement of Conjecture 1.3, which compiles, with `solution` left as `sorry`. The sample space is ((unitInterval)^d)^n with the product measure. Matchings are fixed-point-free involutions, and the cost carries a factor 1/2. The partial result (*) needs the Poincare inequality on the cube, which Mathlib does not provide. It was not formalized.

## Prior art
- cloud/prior.py found only unrelated GitHub issues (trureturing 23274 is about Aldous-Cruz-Feng; physics-commons 3803 is about the complete graph). Some of its queries were rate limited.
- Zenodo, Palomar and Semantic Scholar were blocked and not searched.
- Web search (repeated in the second pass) found only the paper itself. A search hit, preprints.org 202610.1018, was not opened and its title is unknown. The two GitHub issues above were not opened either; they are judged by title only.
