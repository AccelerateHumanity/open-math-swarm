# Szarek–Wolff Conjecture 3.3: counterexample search (route A) and a proof over the complex field

**Source.** S. J. Szarek, P. Wolff, *Radii of Euclidean sections of l_p-balls*, arXiv:2410.15118v2, Conjecture 3.3 (b).

**Statement.** For 1 < p < 2 and r = 2p/(2-p), every real or complex matrix B satisfies ||B : l_2 -> l_p|| >= ||B||_{S_r} (norm over the same scalar field).

**Verdict: partial.** No counterexample was found. Over the complex field the conjecture is true, for all 1 < p < 2 and all matrices (Theorem below). For real scalars this gives only a bound for the norm over complex vectors, which can be larger. Route C (neighbouring folder) had recorded the same complex theorem by the time this proof was found; the two arguments have the same skeleton, reached separately, with a different proof of the entropy inequality (2). Route C also proves the real case for p <= 4/3; I read that proof and found no error. The real case with 4/3 < p < 2 is not settled here.

## Theorem (complex scalars)

E is expectation over independent variables e_1, ..., e_n uniform on the unit circle.

**Lemma 1.** Let Z = sum c_k e_k, x = sum |c_k|^2, 1 <= p <= 2. Then E|1+Z|^p >= (1+x)^{p-1}.

*Proof.* Put t = |1+Z|^2, so E t = 1+x. The function g(p) = log E|1+Z|^p is convex on [1,2] and g(2) = log(1+x). If g'(2) <= log(1+x), then g(p) >= g(2) - (2-p)g'(2) >= (p-1)log(1+x), as claimed. Since g'(2) = E(t log t)/(2(1+x)), we need

(2) E t log t <= 2(1+x) log(1+x).

Fourth moment: E|Z|^4 = 2x^2 - sum|c_k|^4 <= 2x^2, and E(2 Re Z)^2 = 2x, E |Z|^2 Re Z = 0 by rotation invariance, so E t^2 <= 1+4x+2x^2 and E(t-1)^2 <= 2x+2x^2.

*Case x <= 3/2.* For all t > 0

(3) (t+1/2) log t <= (3/2)(t-1) + (1/4)(t-1)^2.

Indeed right minus left, h(t), has h(1) = 0, h'(t) = t/2 - log t - 1/(2t), h'(1) = 0 and h''(t) = (1-1/t)^2/2 >= 0. Next, E log t >= 0: replacing Z by e^{ia}Z does not change its law, and by Jensen's formula the mean of log|1+e^{ia}z| over a is max(0, log|z|). Taking expectations in (3),
E t log t <= (3/2)x + (1/4)(2x+2x^2) = 2x + x^2/2.
From log(1+y) >= y - y^2/2 (y >= 0), integrated, (1+x)log(1+x) >= x + x^2/2 - x^3/6. So the right side of (2) is at least 2x + x^2 - x^3/3, which is >= 2x + x^2/2 for 0 <= x <= 3/2.

*Case x >= 3/2.* By concavity of log for the probability density t/(1+x), E t log t <= (1+x) log(E t^2/(1+x)), and E t^2 <= 1+4x+2x^2 <= (1+x)^3 because x^2+x-1 >= 0. QED

**Lemma 2.** If T is positive semi-definite and 1 <= p <= 2, then E||Te||_p^p >= Tr T^p.

*Proof.* Row i: a = T_ii, b = (T^2)_ii = sum_k |T_ik|^2. If a = 0 the row vanishes and (T^p)_ii = 0. Otherwise |(Te)_i| = a|1+Z| with Z = sum_{k != i} (T_ik/a) e_k conj(e_i); the e_k conj(e_i) are again independent and uniform, and 1+x = b/a^2. Lemma 1 gives E|(Te)_i|^p >= a^{2-p} b^{p-1}. Hölder for the spectral measure of T at the i-th basis vector gives (T^p)_ii <= a^{2-p} b^{p-1}. Sum over i. QED

**Theorem.** ||B : l_2 -> l_p|| >= ||B||_{S_r} over C.

*Proof.* Replacing B by (BB*)^{1/2} changes neither side, so let B be psd and nonzero. Put T = B^{2/(2-p)}, y = T^{p/2}e, S = Tr T^p = Tr B^r. Then By = Te, E|y|^2 = S, and with K the left side
S <= E||By||_p^p <= K^p E|y|^p <= K^p S^{p/2}, so K >= S^{1/p-1/2} = S^{1/r}. QED

Consequence: if ||x||_p <= L||x||_2 on a d-dimensional subspace of C^N, then L >= d^{1/p-1/2} (take B the orthogonal projection).

## Why this does not give the real case

With independent real signs Lemma 2 is false (`check_lemma.py` computes exact averages below Tr T^p). For a real projection P = 1-Q with Q of small normalised trace and small diagonal, a heuristic first-order expansion near p = 2 indicates that one needs sign vectors e for which <e,Qe> is at most about half of its mean Tr Q. Rounding a Gaussian vector gives about (1-2/pi) Tr Q, so correlated signs should suffice in that regime; I have no rigorous argument for general matrices.

## Search

Quantity: R = log(||B||_{2->p}/||B||_{S_r})/(1/p-1/2), which stays of order 1 as p -> 2. The inner maximum is computed from many starting points, so it is a lower bound for the true one; a positive value is safe evidence, a negative one needs checking.

- `search.py`: subgradient descent on B, real and complex, n <= 11, d <= 6, p in {1.1, 4/3, 1.6, 1.9, 1.99}; random, lopsided, sparse and projection starts; three runs of 400 s. The minimum of R was 0 up to rounding (about 1e-13), never negative beyond that.
- `structured.py 1`, `structured.py 2`: descents from random real projections, 8 <= n <= 20, p in {1.5, 1.7, 1.9, 1.99}, 143 descents of 150 steps. All values positive, smallest 2e-5.
- `structured2.py`: 748 real cases: spectral projections and exponentials exp(tA) for cycles, Paley graphs, line graphs and cut spaces of complete graphs and of the Petersen graph, E3 and D4 type vector systems, all-ones matrices; p in {1.5, 1.75, 1.95, 1.999}. Smallest R = 0.0443.
- **False alarm.** `structured.py 0` first printed 18 negative values, all at p = 1.999 (down to -0.150, D4 type system, d = 36, n = 40). They came from the inner power iteration, which converges very slowly near p = 2 and was stopped after 300 steps. With BFGS for the inner maximum (`structured2.py`) every one of the 748 values is positive. Anyone repeating this near p = 2 should expect the same trap.

The search is evidence only; it does not cover large matrices.

## Uncertain points

Prior art: GitHub, local trackers and two web searches gave nothing; Zenodo, the Palomar registry and Semantic Scholar were unreachable. Nothing is formalized in Lean.

## References

- S. J. Szarek, P. Wolff, arXiv:2410.15118v2.
- Jensen's formula (mean of log|1+e^{ia}z|) is standard.
