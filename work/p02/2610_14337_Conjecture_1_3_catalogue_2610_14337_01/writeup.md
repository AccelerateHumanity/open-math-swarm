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

## Numerical evidence (`sim.py`, exact minimum matchings via networkx)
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
- Web search found only the paper itself.
