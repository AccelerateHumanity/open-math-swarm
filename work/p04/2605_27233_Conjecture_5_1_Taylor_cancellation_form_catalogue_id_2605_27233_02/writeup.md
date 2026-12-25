# Conjecture 5.1 (Taylor-cancellation form) of arXiv:2605.27233 is false for d = k = 3

**Source.** "Inhomogeneous Approximation by Sums of Roots", arXiv:2605.27233v1, Section 5, Conjecture 5.1.

**Statement (as printed).** For every d >= 2 and k >= 1 there exist positive integers A_1..A_k, integers u_i, v_i and a nonzero real lambda such that, for infinitely many integers M,

  sum_i A_i ((M+u_i)^d + v_i)^{1/d} = L(M) + lambda M^{-(dk-1)} + O_{d,k}(M^{-dk}),

where L(M) is an integer-valued linear polynomial in M. The paper proves only d = 2, k = 2,3,4 (Proposition 5.2).

**Verdict.** The statement is false. The smallest failing case is d = k = 3. More generally it fails for every d >= 3 and every 3 <= k <= d. The case d = k = 3 is formally verified in Lean (checker PASS, id `own_arXiv_2605_27233_Conjecture_5_1_31fa2296`, file `solution.lean`).

## Proof for general 3 <= k <= d

For large M, ((M+u)^d+v)^{1/d} = (M+u) + sum_{n >= d-1} B_n(u,v) M^{-n}, where
B_n(u,v) = sum_{m>=1, r>=0, dm-1+r=n} binom(1/d,m) binom(1-dm,r) v^m u^r. This series was checked against sympy in `check.py`.

The left-hand side minus L(M) is a convergent power series in 1/M plus a linear part. So the hypothesis along infinitely many M -> +infinity forces two things: L(M) = (sum A_i) M + sum A_i u_i, and c_n := sum_i A_i B_n(u_i,v_i) = 0 for 1 <= n <= dk-2, with c_{dk-1} = lambda.

1. For d-1 <= n <= 2d-2, only m = 1 contributes. Put w_i = A_i v_i. Since binom(1-d,r) != 0, this gives sum_i w_i u_i^r = 0 for r = 0..d-1.
2. Let P(x) = prod_i (x - u_i), which has degree k <= d. Write x^d = Q(x)P(x) + R(x) with deg R < k <= d. Then sum_i w_i u_i^d = sum_i w_i R(u_i) = 0.
3. Since k >= 3, we have 2d-1 <= dk-2, so c_{2d-1} = 0. Only (m,r) = (1,d) and (2,0) contribute, which gives (1/d) binom(1-d,d) sum_i w_i u_i^d + binom(1/d,2) sum_i A_i v_i^2 = 0. The first sum is 0 and binom(1/d,2) != 0, so sum_i A_i v_i^2 = 0. Since every A_i > 0, every v_i = 0.
4. Then each term equals A_i (M+u_i) exactly. So the left-hand side minus L(M) is 0 for large M, which forces lambda M^{-(dk-1)} = O(M^{-dk}), that is lambda = 0. This is a contradiction.

The integrality of L, u_i and v_i is never used. The argument also holds for real u_i, v_i, for real L(M) = alpha M + beta, and for the rational weights in the paper's closing remark.

## The Lean proof (d = k = 3)

The Lean proof is self-contained and avoids power series:

- **Per-term expansion with an explicit error bound.** Let y = ((M+u)^3+v)^{1/3}, t = M+u and q = t + v/(3t^2) - v^2/(9t^5). Then |y - q| <= |y^3 - q^3|, because y^2+yq+q^2 >= 3q^2/4 >= 1 once q >= 2. Also y^3 - q^3 is an explicit O(t^{-6}). The difference between q and the Laurent polynomial in 1/M is bounded by explicit O(M^{-6}) estimates.
- **Coefficient extraction.** Suppose c1 M + c0 + e2/M^2 + ... + e5/M^5 = O(M^{-6}) on an infinite set of naturals. Multiplying by M^5 gives a polynomial bounded by K/M on that set. Such a polynomial must be 0: a nonzero constant stays away from 0, and a nonconstant polynomial tends to infinity in absolute value (Mathlib `Polynomial.abs_tendsto_atTop`).
- **Algebra.** Vieta (u^3 = s1 u^2 - s2 u + s3 for each u_i) gives sum A v u^3 = 0. Then the M^{-5} coefficient gives sum A v^2 = 0, so v_i = 0 and then lambda = 0.

## Formalization conventions (please check)

- M ranges over the natural numbers, so the asymptotics are taken as M -> +infinity. This is the regime of the Taylor expansion in the paper. If negative integers M were also allowed, then for odd d the real d-th root gives ((M+u)^d+v)^{1/d} = -((M'-u)^d - v)^{1/d} with M' = -M -> +infinity. That is the same problem with (u, v, L) replaced by (-u, -v, -L), so the disproof still applies. For even d the radicand is eventually negative as M -> -infinity. This remark is not formalized.
- "for infinitely many M, ... + O(M^{-dk})" is formalized as: there exists C such that the set of M where |LHS - L(M) - lambda/M^{dk-1}| <= C/M^{dk} is infinite.
- L(M) = alpha M + beta with alpha m + beta an integer for every integer m.
- The d-th root is `Real.rpow` with exponent 1/d. For M large the radicand is positive, so this is the usual real root.

## Remarks and what remains open

- The paper says the conjecture is "equivalent" to g_{k,d}(N) << N^{-(k-1/d)}. In fact Conjecture 5.1 only implies that bound. Nothing here addresses the bound on g_{k,d} itself, which may still be true.
- For d = 2, the case k = 3 is not covered by the argument (it needs k <= d), which is consistent with the paper's examples. k = 2 works for every d, for example (M^d+1)^{1/d} + (M^d-1)^{1/d}. k = 1 is trivial.
- Still open: k > d >= 3, for example d = 3 and k = 4.

## Files

- `check.py`: sympy checks of B_n, of the truncated expansion used in Lean, and of the Vieta identity.
- `solution.lean`: the accepted Lean disproof (`theorem solution : ¬ Statement`).

## Sources

The arXiv paper was read in full text through the local bulk copy. The prior-art search (cloud/prior.py and WebSearch) found no settlement. GitHub issue search was rate-limited, and Zenodo, Semantic Scholar and Palomar were blocked.
