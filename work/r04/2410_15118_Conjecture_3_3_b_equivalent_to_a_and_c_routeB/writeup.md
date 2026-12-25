# Conjecture 3.3 of Szarek-Wolff: complex scalars for all p; real scalars for p <= pi/(pi-1)

**Source.** S. J. Szarek, P. Wolff, *Radii of Euclidean sections of l_p-balls*, arXiv:2410.15118v2, Conjecture 3.3.

**Statement.** Let 1 < p < 2, q = p' = p/(p-1), r = 2p/(2-p), s = r/2 = p/(2-p).
(b) ||B : l_2 -> l_p|| >= ||B||_{S_r} for all matrices B; equivalently
(c) ||A : l_q -> l_p|| >= ||A||_{S_s} for all positive semi-definite A.
The paper speaks of "(real or complex) matrices of arbitrary size"; the operator norm is taken over the scalar field in question.
With A = BB*, ||A : l_q -> l_p|| = ||B : l_2 -> l_p||^2 = max { z*Az : ||z||_q <= 1 } and ||A||_{S_s} = ||B||_{S_r}^2.

**Verdict: partial.** The conjecture is not fully settled.

- **Theorem 1.** Over the complex field, (b) and (c) hold for all 1 < p < 2 and all matrices.
- **Theorem 2.** Over the real field, (b) and (c) hold for all matrices when 1 < p <= pi/(pi-1) = 1.4669... This includes p = 4/3, where ||A||_{S_s} is the Hilbert-Schmidt norm.
- **Corollary 3.** For real matrices and every 1 < p < 2, ||B : l_2 -> l_p|| >= k_p ||B||_{S_r}, k_p = sqrt(2) (mean of |cos|^p)^{1/p}. For p >= pi/(pi-1), k_p >= 0.953, and k_p -> 1 as p -> 2.

Applied to orthogonal projections, Theorems 1 and 2 give lambda' >= d^{1/p-1/2} for d-dimensional subspaces, in the same ranges.
**Open:** real scalars, pi/(pi-1) < p < 2, with constant exactly 1.

**Relation to the parallel folders.** routeA also has Theorem 1, with a proof close to that of routeC, and wider counterexample searches, all negative. The routeC folder independently has Theorem 1 (a different proof), the real case p <= 4/3 for all matrices, and the real case p <= pi/(pi-1) for projections only. Theorem 1 below was found before that folder was read. New here compared with it: Theorem 2 for all real matrices with 4/3 < p <= pi/(pi-1), Corollary 3, the second proof of Theorem 1, and the numerical evidence in the last section.

## 1. Complex scalars

theta = (theta_k) denotes independent uniform variables on the unit circle; 0 log 0 = 0.

**Lemma 1.** Let sum |b_k|^2 = 1, c = |b_1|^2 > 0, Y = |sum b_k theta_k|^2. Then E Y log Y <= -log c.

*Proof.* EY = 1 and EY^2 = 2 - sum |b_k|^4 <= 2. By Jensen for the probability Y dP, E Y log Y <= log EY^2 <= log 2. This settles c <= 1/2.
Let c > 1/2, v = 1 - c, t = |sum_{k>=2} b_k theta_k|^2. Then Et = v and Et^2 <= 2v^2. The rotational invariance of sum_{k>=2} b_k theta_k allows us to average first over the relative angle. Put h(t) = mean over phi of |sqrt(c) + sqrt(t) e^{i phi}|^2 log|sqrt(c) + sqrt(t) e^{i phi}|^2.
For |zeta| = R < 1, |1+zeta|^2 = 1 + R^2 + 2 Re zeta and log|1+zeta|^2 = 2 Re(zeta - zeta^2/2 + ...), so the angular mean of |1+zeta|^2 log|1+zeta|^2 is 2R^2 (also at R = 1, by continuity). Hence
h(t) = (c+t) log c + 2t for t <= c, and h(t) = (c+t) log t + 2c for t >= c.
So h(t) = (c+t) log c + 2t + c e(t/c), with e(u) = 0 for u <= 1 and e(u) = (u+1) log u - 2(u-1) for u >= 1.
Claim: e(u) <= u^2/8. For u >= 1 let f(u) = u^2/8 - e(u). Then f'(u) = u/4 - log u - 1/u + 1 and f''(u) = 1/4 - 1/u + 1/u^2 = (1/2 - 1/u)^2 >= 0. As f(1) = 1/8 and f'(1) = 1/4, f > 0.
Therefore E Y log Y <= log c + 2v + (1/(8c)) 2v^2 <= log c + 2v + v^2/2, using c > 1/2.
Since -log c = -log(1-v) >= v + v^2/2, we get 2(-log c) >= 2v + v^2 >= 2v + v^2/2, i.e. log c + 2v + v^2/2 <= -log c. QED

**Lemma 2.** Let rho be a positive definite Hermitian matrix with trace 1. There is a vector zeta in C^N, |zeta| = 1, with
<zeta, (log rho) zeta> - sum |zeta_i|^2 log|zeta_i|^2 >= 0.

*Proof.* Let z = rho^{1/2} theta, so E zz* = rho and E<z, (log rho) z> = Tr rho log rho. Fix i and put c_i = ((rho^{1/2})_ii)^2 / rho_ii > 0. Row i of rho^{1/2} has square norm rho_ii, so Lemma 1 gives
E|z_i|^2 log|z_i|^2 <= rho_ii (log rho_ii - log c_i).
Let mu be the spectral measure of rho at e_i. Then d nu = lambda d mu/rho_ii is a probability measure, and by Jensen
(rho log rho)_ii = rho_ii * (-2) ∫ log(lambda^{-1/2}) d nu >= -2 rho_ii log((rho^{1/2})_ii/rho_ii) = rho_ii (log rho_ii - log c_i).
Summing, E sum |z_i|^2 log|z_i|^2 <= Tr rho log rho. Let T = |z|^2 > 0 and z = sqrt(T) zeta. As sum |z_i|^2 log|z_i|^2 = T sum |zeta_i|^2 log|zeta_i|^2 + T log T,
E T ( <zeta, log rho zeta> - sum|zeta_i|^2 log|zeta_i|^2 ) >= E T log T >= (ET) log(ET) = 0. So some zeta works. QED

**Proof of Theorem 1.** By continuity and homogeneity let A be positive definite with Tr A^s = 1. Put rho = A^s and tau = 1/s = 2/p - 1 in (0,1); then 1 - tau = 2/q. We need z with z* rho^tau z >= 1 and ||z||_q = 1.
Take zeta from Lemma 2, w_i = |zeta_i|^2, sum w_i = 1. For t in [0,1] let
F(t) = max over unimodular xi of | rho^{t/2} w^{(1-t)/2} xi |, where (w^a xi)_i = w_i^a xi_i on the support of w and 0 off it.
The vector function g(x+iy) = rho^{(x+iy)/2} w^{(1-x-iy)/2} xi is analytic and bounded on the strip 0 <= x <= 1. Since rho^{iy/2} is unitary and commutes with rho^{x/2}, and w^{-iy/2} xi is again unimodular, |g(x+iy)| <= F(x). As F(0) = 1, the three lines theorem on 0 <= x <= tau gives F(e) <= F(tau)^{e/tau} for 0 < e < tau.
Let zeta_i = w_i^{1/2} xi_i. Then F(e)^2 >= <w^{(1-e)/2} xi, rho^e w^{(1-e)/2} xi> = 1 + e( <zeta, log rho zeta> - sum w_i log w_i ) + O(e^2) >= 1 - O(e^2).
So F(tau) >= (1 - O(e^2))^{tau/(2e)} -> 1 as e -> 0. If xi attains F(tau), then z = w^{(1-tau)/2} xi satisfies z* rho^tau z >= 1 and sum |z_i|^q = sum w_i^{(1-tau)q/2} = sum w_i = 1. QED

## 2. Real scalars

Let A be real psd. A zero diagonal entry gives a zero row and column; delete these. For C psd with c_i = C_ii > 0 let R_ij = C_ij (c_i c_j)^{-1/2}, let g be Gaussian with covariance R, and u = sign(g). Grothendieck's identity: E u_i u_j = (2/pi) arcsin R_ij.

**Case 1 < p <= 4/3 (1 < s <= 2).** Take C = A, a_i = A_ii, z_i = a_i^{(s-1)/2} u_i. As (s-1)q/2 = s, ||z||_q^q = S := sum a_i^s. With x arcsin x >= x^2 and value pi/2 at x = 1,
E z^T A z >= S + (2/pi)(Q - S), Q := sum_ij A_ij^2 (a_i a_j)^{(s-2)/2} >= S.
Since 2/pi >= 1/2, this is >= (S+Q)/2 >= (SQ)^{1/2}. Hence ||A : l_q -> l_p|| >= (SQ)^{1/2} S^{-2/q} = Q^{1/2} S^{1/s-1/2}, as 2/q = 1 - 1/s.
Let D = diag(a_i^{(2-s)/4}) and A = D Y D. Then ||Y||_{S_2}^2 = Q, and Hölder for Schatten norms with 1/s = 1/2 + 1/m, m = 2s/(2-s), gives ||A||_{S_s} <= ||D||_{S_{2m}}^2 ||Y||_{S_2} = S^{1/m} Q^{1/2} = S^{1/s-1/2} Q^{1/2} (for s = 2, D = 1).

**Case 4/3 <= p <= pi/(pi-1).** Put alpha = q/2 - 1, so 1/alpha = s - 1 and pi/2 - 1 <= alpha <= 1. Take C = A^{1/alpha}, so A = C^alpha and A^s = C^{1+alpha}, and z_i = c_i^{1/2} u_i, so ||z||_q^q = sum c_i^{1+alpha}.

*Step 1.* For any z, if Lambda = ||A : l_q -> l_p||, then z^T A z <= Lambda ||z||_q^2, and by Young's inequality with exponents 1+alpha and (1+alpha)/alpha
(1+alpha) z^T A z <= alpha Lambda^s + ||z||_q^q.
(Here s = (1+alpha)/alpha and (||z||_q^2)^{1+alpha} = ||z||_q^q.) So it suffices to show
(*) (1+alpha) E z^T A z - sum c_i^{1+alpha} >= alpha Tr C^{1+alpha}.

*Step 2.* arcsin x = x + sum_{k>=1} a_k x^{2k+1} with a_k >= 0 and sum a_k = pi/2 - 1. Hence E zz^T = (2/pi) C + (1 - 2/pi) C∘T, where ∘ is the entrywise product and T_ij = (pi/2-1)^{-1} sum a_k R_ij^{2k}. T is psd by Schur's theorem, T_ii = 1 and T_ij >= 0.

*Step 3.* Let B = C^{(1+alpha)/2}. Then Tr C^alpha (C∘T) >= sum_ij T_ij B_ij^2 >= sum_i B_ii^2.
Write T = sum_m t_m t_m^T and D = diag(t_m). Then C∘(t_m t_m^T) = DCD, and in an eigenbasis of C
Tr C^alpha D C D = sum_{k,l} (1/2)(l_k^alpha l_l + l_k l_l^alpha) |D_kl|^2 >= sum_{k,l} (l_k l_l)^{(1+alpha)/2} |D_kl|^2 = Tr B D B D = sum_ij B_ij^2 t_m(i) t_m(j). Sum over m; then use T_ij >= 0 and T_ii = 1.

*Step 4.* With theta = 2/pi - alpha(1 - 2/pi), so 1 - theta = (1+alpha)(1 - 2/pi), (*) follows from
theta Tr B^2 + (1-theta) sum B_ii^2 >= sum c_i^{1+alpha}. This holds for each i separately. Let X = lambda^{(1+alpha)/2} on the spectral probability measure of C at e_i, and gamma = 2/(1+alpha) in [1,2). Then (B^2)_ii = E X^2, B_ii = E X and c_i^{1+alpha} = (E X^gamma)^{2/gamma}. By Hölder, with 1/gamma = (1-t) + t/2, i.e. t = 1 - alpha,
(E X^gamma)^{2/gamma} <= (EX)^{2(1-t)} (E X^2)^t <= (1-t)(EX)^2 + t E X^2 <= (1-theta)(EX)^2 + theta E X^2,
where the last step uses (EX)^2 <= E X^2 and theta >= t. Finally theta >= 1 - alpha is equivalent to alpha >= pi/2 - 1, i.e. q >= pi, i.e. p <= pi/(pi-1). QED

**Proof of Corollary 3.** Let B be real and let z be a complex unit vector with ||Bz||_p >= ||B||_{S_r} (Theorem 1). For real phi put x_phi = Re(e^{i phi} z). With m = mean of |cos|^p, the mean over phi of ||B x_phi||_p^p is m ||Bz||_p^p, while the mean of |x_phi|^2 is 1/2, so the mean of |x_phi|^p is at most 2^{-p/2}. So the real norm L satisfies L^p 2^{-p/2} >= m ||B||_{S_r}^p. QED

## 3. What stops the real case, and evidence there

- For a real matrix, Theorem 1 only bounds the norm on complex vectors, which can be larger than the real one.
- Independent signs in place of theta fail: for projections close to coordinate projections the analogue of Lemma 2 has the wrong sign (`real_ansatz.py`, rows "independent").
- The vectors z of Section 2 leave the range of A, which is too expensive as p -> 2. The threshold pi/(pi-1) belongs to this choice of z and to the estimates in Steps 3 and 4.
- **Candidate that survived all tests (not proved).** For real psd C let u = sign(g), g Gaussian with covariance C. Is
E ||Cu||_p^p - (p/2) E u^T C^p u >= (1 - p/2) Tr C^p ?
By Young's inequality this would imply the real conjecture for that p (apply it with C = B^{2/(2-p)}, B psd, and x = C^{p/2} u, for which Bx = Cu). In 1000 random tests of sizes 3 to 10, with p in {1.5, 1.6, 1.7, 1.8, 1.9} (`real_ansatz_p.py`), it was never violated beyond rounding; its p -> 2 limit survived 1500 tests (`real_ansatz.py`), the lowest value being -0.00002, within Monte Carlo error. The matrices tested were random, near-coordinate projections, the simplex projection and near-diagonal ones.
- `real_search.py` minimised ||B : l_2 -> l_p||/||B||_{S_r} over real N x d matrices with 2 <= d <= 4, d <= N <= d+3, p in {1.5, 1.6, 1.75, 1.9, 1.97}. Every minimum found was 1 up to optimisation error, and none was below 1. The inner maximum is a local search, so this is evidence only.

## 4. Checks

`check_lemmas.py` tests Lemma 1, the matrix inequality in Lemma 2 (400 cases each, Monte Carlo) and the exact expectations in both real cases (20000 random matrices each, smallest ratio 1 up to rounding). The smallest slack seen for Lemma 1 was -0.0016 with 40000 samples per case; I attribute it to sampling error in cases where the true slack is close to 0, and did not rerun those cases with more samples. The proofs do not use these computations.

Lean: `draft.lean` contains the statement only. No proof has been formalized.

## 5. Prior art

`cloud/prior.py` and two web searches found nothing that settles the statement. Zenodo, the Palomar registry and Semantic Scholar could not be reached, so novelty is not certain.

## References

- S. J. Szarek, P. Wolff, arXiv:2410.15118v2.
- Standard tools: Hadamard's three lines theorem, Grothendieck's identity for signs of Gaussians, Schur's product theorem, Hölder's inequality for Schatten norms.
