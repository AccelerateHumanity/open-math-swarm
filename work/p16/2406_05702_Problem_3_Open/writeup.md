# The dual of Philo's problem: the inequality fails for every p != 1

**Source.** Y. N. Aliyev, *The dual of Philo's shortest line segment problem*, arXiv:2406.05702v7, Problem 3 (Open).

**Verdict.** Settled, with the answer the author expected: for every real p != 1 there are a triangle CDE and a point C1 for which the inequality is false. Complete proof below; formal proof accepted by our Lean checker (`solution.lean`, id `own_arXiv_2406_05702_Problem_3_8741ec91`).

## Statement

Let p != 1 be real, CDE a triangle, K on segment DE with |DK|/|KE| = (|DC|/|CE|)^p, L and M the feet of the perpendiculars from K to the lines CD and CE, and A, B the points with vec(AC) = vec(DL), vec(BC) = vec(EM). For C1 != C let the rays C1A, C1B meet the line DE at D1, E1. Problem 3 asks whether always

    J(|C1D1|, |C1E1|) > J(|CD|, |CE|),   J(x,y) = (x^p + y^p)^(1/p),  J(x,y) = xy for p = 0.

The paper writes: "It seems that p = 1 is a unique case when the inequality is always true."

**Conventions.**

* As printed, Problem 3 does not say on which side of DE the point C1 lies. The introduction of the paper puts it on the same side as A and B. This is needed: if A and B are on C's side and C1 is just across the line DE, both rays meet DE at once, both lengths are close to 0, and the inequality fails trivially, even for p = 1. We require C1 to be strictly on the same side as C. This makes the counterexamples stronger; they also answer the literal question.
* Problem 3 takes A and B on the *lines* CD and CE. The introduction describes A and B as lying between the line DE and the moving point, and Theorem 2.1 (p = 1) assumes acute angles at D and E. Our counterexamples satisfy all of this.

**Theorem.** For every real p != 1 there are a triangle CDE with acute angles at D and E, for which A and B are strictly inside the sides CD and CE, and a point C1 != C on the same side of DE as C, with J(|C1D1|, |C1E1|) < J(|CD|, |CE|).

## Proof

**1. The configuration.** Put C = 0, u = D, v = E, r = |u|, s = |v|, u.v = -rsk with 0 < k < 1 (obtuse angle at C, so the angles at D and E are acute). Let rho = (r/s)^p, m = 1/(1+rho), l = rho/(1+rho). Then K = mu + lv. Projecting K on the two lines and using A = D - L, B = E - M gives

    A = a u,  a = l(1 + ks/r);     B = b v,  b = m(1 + kr/s).

Let kappa = (s/r)^(p-1), so rho*kappa*s = r, and assume kappa < 1. At k = kappa (which means CK is perpendicular to CD) we get a = 1, that is A = D, and

    b = beta := kappa(s + kappa r)/(kappa s + r),   0 < beta < 1,

since kappa s + kappa^2 r < kappa s + r. Both a and b increase with k. So for k = kappa - t with small t > 0 we have 0 < a < 1 and 0 < b < 1: A and B are strictly inside the sides.

**2. The limit.** Fix psi in (0,1]. Let E1 = E + (1-b)psi(D - E), a point of the line DE, and C1 = B - t(E1 - B), with k = kappa - t. Let f(xu + yv) = x + y, so f = 0 at C and f = 1 on DE. Then f(C1) = b - t(1-b). For small t > 0 this lies in (0, a), so C1 != C, C1 is on C's side of DE, the ray C1B meets DE at E1, and the ray C1A meets DE at the point D1 = C1 + tau(A - C1), tau = (1-f(C1))/(a-f(C1)) > 0. As t -> 0+ we have k -> kappa, a -> 1, b -> beta, tau -> 1, hence

    |C1D1| -> X = |D - beta E|,             X^2 = r^2 + beta^2 s^2 + 2 beta r s kappa,
    |C1E1| -> Y = (1-beta)|E + psi(D-E)|,   Y^2 = (1-beta)^2 (psi^2 r^2 + (1-psi)^2 s^2 - 2psi(1-psi) r s kappa).

Both limits are positive and J is continuous at positive arguments. So it is enough to find r, s, psi with kappa < 1 and

    J(X, Y) < J(r, s).                                                    (*)

**3. The case p < 1.** Take s = 1, psi = 1, and r > 0 so small that 2r^(1-p) + r < 1. Here kappa = r^(1-p) < 1 and beta = kappa(1 + kappa r)/(kappa + r). The inequality r + beta < 1 is equivalent to kappa^2 + kappa + r < 1, which holds because kappa^2 < kappa. So X <= r + beta < 1 = s, and Y = (1-beta) r < r. J is strictly increasing in each argument for every p (for p < 0 too, and for the product at p = 0) and symmetric, so (*) holds.

**4. The case p > 1.** Take r = 1, kappa = sigma := s^(p-1), g = s + sigma, and s in (0,1) so small that g <= 1/(40p). Then s^p = s sigma =: S and beta = sigma g/(1 + s sigma) <= sigma g <= g^2. Take psi = s g/4. Set

    z = p(beta S + beta^2 s^2/2),     y = p(beta + g^2/8).

*Bound for X.* X^2 = 1 + 2 beta S + beta^2 s^2 <= exp(2z/p), so X^p <= e^z <= 1/(1-z), once z < 1.

*Bound for Y.* The bracket in Y^2 equals s^2 - 2 psi s g + psi^2(1 + s^2 + 2s sigma) = s^2(1 - g^2/2) + (s^2 g^2/16)(1 + s^2 + 2s sigma) <= s^2(1 - g^2/4), because 1 + s^2 + 2s sigma <= 4. With 1 - beta <= e^(-beta) this gives Y <= s exp(-beta - g^2/8), so Y^p <= S e^(-y) <= S/(1+y).

*Comparison.* It remains to show 1/(1-z) + S/(1+y) < 1 + S, that is z(1+y) < S y (1-z). We have:

* beta s^2 <= sigma g s^2 <= S g, so z <= p S beta (1 + g/2);
* p g^2 <= g/40, so y <= (9/8) p g^2 <= g/20 and z <= p g^2 (1 + g/2) <= g/20 < 1.

Dividing by pS, it suffices that beta(1 + g/2)(1 + y) < (beta + g^2/8)(1 - z). As g <= 1/40, the left side is at most beta(1 + g) <= beta + g^2/40. The right side is at least beta + g^2/8 - (9/8)g^2/40. Since 1/40 + 9/320 = 17/320 < 1/8, the inequality holds. So X^p + Y^p < 1 + s^p, which is (*). QED

## Verification

* `solution.lean`: `Statement` is "for every real p != 1, the inequality does not hold for all triangles and all C1", with C1 on C's side of DE. The lemma `strong` proves the full Theorem, with acute angles at D and E and A, B strictly inside the sides. Axioms used: propext, Classical.choice, Quot.sound.
* `verify.py` rebuilds K, L, M, A, B, D1, E1 from the definitions, for 16 values of p from -20 to 10, including 0, 0.99 and 1.01, with 4000-digit arithmetic. The difference J(new) - J(old) is negative every time. Near p = 1 the relative gap is tiny (about 1e-30 at p = 0.99 and 6e-167 at p = 1.01) because the family uses very small r or s; this is why a random scan does not find such examples. No attempt was made to optimise the gap.

## What remains uncertain

* Prior art. Web searches found only the paper itself. The GitHub search was largely rate-limited, and Zenodo, the Palomar registry and Semantic Scholar could not be reached, so an earlier solution there cannot be excluded.
* The restriction of C1 to C's side of DE is our reading of the paper, explained above. It does not weaken the result.

## References

* Y. N. Aliyev, The dual of Philo's shortest line segment problem, arXiv:2406.05702v7.
