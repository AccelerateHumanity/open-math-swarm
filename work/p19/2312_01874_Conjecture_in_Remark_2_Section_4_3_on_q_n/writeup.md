# The infimum of P[Bin(tn-1, 1/n) < t] is attained at t = 1

**Source.** Y. Babichenko, M. Feldman, R. Holzman, V. V. Narayan, *Fair Division via Quantile Shares*, arXiv:2312.01874v1, Remark 2 (Section 4.3).

**Statement.** For n >= 2 let q_n = inf over integers t >= 1 of P[Y_t < t], where Y_t ~ Bin(tn-1, 1/n). The authors "conjecture that in fact q_n = (1-1/n)^(n-1), i.e., for any given n the infimum is attained at t = 1".

**Verdict.** True. More is proved: a_t := P[Y_t < t] is nondecreasing in t for every n >= 2, constant (= 1/2) for n = 2, and strictly increasing for n >= 3. The conjecture and the monotonicity (`Swarm.A_mono`) are proved in Lean 4 in `solution.lean` (submission `own_arXiv_2312_01874_Conjecture_in_Remark_2_96eba16e`, axioms propext, Classical.choice, Quot.sound). The strictness statement is proved only here, not in Lean.

By the authors' own remark (Proposition 6 and the uniform matroid of rank t on tn-1 goods), it follows that (1-1/n)^(n-1) is the critical quantile for matroid-rank valuations, for every n.

## Proof

Write m = n-1 >= 1, N = tn-1, F_t(p) = P[Bin(N,p) <= t-1], so a_t = F_t(1/n) and a_1 = (1-1/n)^(n-1).

**1. Derivative of the tail.** Telescoping gives
F_t'(p) = -D_t p^(t-1) (1-p)^(tm-1), with D_t = (N-t+1) C(N,t-1) > 0. With f(p) = p(1-p)^m this is -D_t f(p)^(t-1) (1-p)^(m-1).
The function f increases on [0,1/n] and decreases on [1/n,1].

**2. A rational parametrization of pairs with equal f.** For r in [0,1] put

T = 1 + r + ... + r^(m-1), S = T + r^m = 1 + rT, x(r) = r^m/S, y(r) = 1/S.

Then 1-x = T/S and 1-y = rT/S, so f(x(r)) = f(y(r)) = r^m T^m / S^(m+1) =: s(r). Moreover x(0) = 0, y(0) = 1, x(1) = y(1) = 1/n.
The function x is nondecreasing, because r^m u^i >= u^m r^i for u <= r and i <= m. Hence x(r) <= 1/n, and s = f(x(r)) is nondecreasing. For m >= 1 both are strictly increasing on [0,1].

Let P = S'(r) = sum_{j<m} (j+1) r^j. Since (1-r)P = T - m r^m, we get mS - rP = nT - P, hence

x' = r^(m-1) (nT - P)/S^2, y' = -P/S^2.

**3. Comparison function.** For a real number a let

K_t(r) = (1-a) F_t(y(r)) - a (1 - F_t(x(r))).

Then K_t(0) = 0 (as F_t(1) = 0 and F_t(0) = 1) and K_t(1) = a_t - a. By steps 1 and 2,

K_t'(r) = D_t s(r)^(t-1) W(r) [P(r) - a n T(r)], W = (rT/S)^(m-1)/S^2.

The bracket and W do not depend on t.

**4. The bracket changes sign at most once.** P/T is nondecreasing: for u <= v,
2 (P(v)T(u) - P(u)T(v)) = sum_{i,j<m} (i-j)(v^i u^j - v^j u^i) >= 0, since every term is nonnegative. For m >= 2 and u < v it is strictly positive (take {i,j} = {0,1}).

**5. Conclusion.** Fix t and t' = t + d, and take a = a_t. Then K_t(0) = K_t(1) = 0, so Rolle's theorem gives c in (0,1) with K_t'(c) = 0. As s(c), W(c), D_t > 0, this means P(c) = a n T(c). By step 4, P - a n T is <= 0 on [0,c] and >= 0 on [c,1]. Put

J(r) = D_t K_{t'}(r) - D_{t'} s(c)^d K_t(r).

Then J'(r) = D_t D_{t'} s(r)^(t-1) W(r) (s(r)^d - s(c)^d) (P(r) - a n T(r)) >= 0, because s is nondecreasing and both factors change sign at c in the same direction. So 0 = J(0) <= J(1) = D_t (a_{t'} - a_t), that is a_{t'} >= a_t. With t = 1 this gives q_n = a_1 = (1-1/n)^(n-1). QED

**Strictness.** Let d >= 1. If n >= 3 (m >= 2), P/T and s are strictly increasing, so J' > 0 on (0,1) except at c, and a_{t'} > a_t. If n = 2 (m = 1), P/T = 1 is constant, the bracket vanishes at c and hence identically, J is constant and a_{t'} = a_t = a_1 = 1/2.

## Checks

`check.py` (exact rational arithmetic) confirms the monotonicity for 2 <= n <= 30 and t <= 30, strict for n >= 3, and tests the identities of steps 1 to 3 for m <= 7, t <= 4 at three rational values of r. The tail derivative is tested by a difference quotient.

The Lean statement uses Mathlib's measure `ProbabilityTheory.binomial` and an infimum over the positive integers.

## Prior work and what was not checked

By the incomplete beta identity, a_t = P[Beta(t, t(n-1)) >= 1/n], the probability that a Beta variable exceeds its mean, with both parameters scaled by t. Related literature:

- I. Arab, P. E. Oliveira, T. Wiklund, *Convex transform order of Beta distributions with some consequences*, arXiv:2005.08204 (read: Corollaries 7, 8). P[X >= E X] is increasing in a and decreasing in b. Scaling both parameters moves in opposite directions, so this does not give the result; it does give a_t > 1/e for every t, which already improves the bound of Proposition 6 for individual t.
- *The Bunching and Monotonicity Properties of Families of Probability Distributions*, arXiv:2406.02894 (read in part). Theorem 4.3 shows that two such distribution functions cross once, but does not locate the crossing point relative to the mean.
- T. Wiklund, arXiv:2308.05435 (read in part). Theorem 3 treats Beta(pn+a, (1-p)n+b) evaluated at p, under conditions on a and b.
- K. Hornik, *Two Monotonicity Results for Beta Distribution Functions*, Entropy 26 (2024) 938. Only a search extract was seen; it describes monotonicity in one parameter with the other fixed.
- **K. Alam, *A note on the incomplete beta function*, Clemson University technical report, 1979 (DTIC ADA083529). Could not be opened.** Extracts say that its Theorem 1.2 proves I_p(rho n + gamma, (1-rho) n + delta) decreasing in n for small p and increasing for large p, with thresholds defined as roots of an equation, and that a binomial version holds. If its range includes p = rho, the inequality here would follow from it. This should be checked before calling the inequality new.
- S. E. Alm, *On monotonicity of some binomial probabilities*, U.U.D.M. Report 2010:12, and the journal version of the source paper could not be opened either.

Our prior-art lookup found no solution. Several GitHub queries hit rate limits, and Zenodo, Palomar and the citation service were unreachable. No source seen settles the conjecture.
