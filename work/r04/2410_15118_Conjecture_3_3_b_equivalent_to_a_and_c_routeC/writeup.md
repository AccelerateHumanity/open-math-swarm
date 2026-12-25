# Conjecture 3.3 of Szarek–Wolff: complex scalars (all p), real scalars for p <= 4/3

**Source.** S. J. Szarek, P. Wolff, *Radii of Euclidean sections of l_p-balls*, arXiv:2410.15118v2, Conjecture 3.3.

**Statement.** Let 1 < p < 2, p' = p/(p-1), r = 2p/(2-p), s = r/2 = p/(2-p).
(b) ||B : l_2 -> l_p|| >= ||B||_{S_r}, for every matrix B.
(c) ||A : l_{p'} -> l_p|| >= ||A||_{S_s}, for A positive semi-definite.
The paper intends real or complex matrices of any size, with operator norms over the same scalar field.
(b) and (c) are equivalent: for A = BB*, ||A : l_{p'} -> l_p|| = ||B : l_2 -> l_p||^2 and ||A||_{S_s} = ||B||_{S_r}^2.

**Verdict: partial.** Proved below:

- **Theorem 1.** Over the COMPLEX field, (b) and (c) hold for all 1 < p < 2 and all matrices. So if a d-dimensional subspace E of C^N has ||x||_p <= L ||x||_2 on E, then L >= d^{1/p-1/2}.
- **Theorem 2.** Over the REAL field, (b) and (c) hold for all 1 < p <= 4/3 and all matrices (p = 4/3 is the Hilbert–Schmidt case).
- **Theorem 3.** For REAL subspaces E of dimension d, L >= d^{1/p-1/2} for all 1 <= p <= pi/(pi-1) = 1.4669...

**Not proved:** real scalars with 4/3 < p < 2 (for subspaces, pi/(pi-1) < p < 2). For a real matrix B, Theorem 1 only bounds the norm of B on complex vectors, which can exceed the norm on real vectors.

## Theorem 1 (complex)

u = (u_j) denotes independent uniform variables on the unit circle.

**Lemma 1.** Let W = sum c_j u_j (finite), s = E|W|^2 = sum |c_j|^2 (a local use of the letter s), X = 1 + W. For 1 <= p <= 2, E|X|^p >= (1+s)^{p-1}.

*Proof.* F(p) = log E|X|^p is finite and convex on [1,2] (EX = 1, so X is not a.s. 0), and F(2) = log(1+s). If
(1) F'(2) <= F(2),
then F(p) >= F(2) - (2-p)F'(2) >= (p-1)F(2), which is the claim. With Y = |X|^2, (1) reads
(2) E Y log Y <= 2(1+s) log(1+s).
Let T = |W|^2. Then ET = s and ET^2 = 2s^2 - sum|c_j|^4 <= 2s^2.

*Case s >= 1.* W is rotation invariant, so EY^2 = E(1+T+2Re W)^2 = 1+4s+ET^2 <= 1+4s+2s^2 <= (1+s)^3, as s^2+s-1 >= 0. By Jensen for the probability measure Y dP/(1+s), E Y log Y <= (1+s) log(EY^2/(1+s)) <= 2(1+s) log(1+s).

*Case s <= 1.* W and e^{it}W have the same law, so E Y log Y = E psi(T), where psi(t) is the mean of |1+z|^2 log|1+z|^2 over |z|^2 = t.
For t < 1, |1+z|^2 = 1+t+2Re z and log|1+z|^2 = 2Re(z - z^2/2 + ...), so psi(t) = 2t.
For t > 1, writing |1+z|^2 = t|1+1/z|^2 gives psi(t) = (1+t) log t + 2. At t = 1 both give 2, by continuity.
Claim: psi(t) <= 2t + t^2/4. For t <= 1 this is clear. For t >= 1 put g(t) = 2t + t^2/4 - 2 - (1+t) log t. Then g(1) = 1/4, g'(t) = 1 + t/2 - log t - 1/t, g'(1) = 1/2, and g'' = 1/2 - 1/t + 1/t^2 > 0. So g > 0.
Hence E Y log Y <= 2s + s^2/2. It remains to see k(s) = (1+s)log(1+s) - s - s^2/4 >= 0 on [0,1]: k(0) = 0 and k'(s) = log(1+s) - s/2 is concave, 0 at s = 0 and positive at s = 1, so k' >= 0 there. This proves (2). QED

**Lemma 2.** If C is a complex psd matrix and 1 <= p <= 2, then E ||Cu||_p^p >= Tr C^p.

*Proof.* Fix a row k and put a = C_kk, b = (C^2)_kk = sum_j |C_kj|^2. If a = 0 the row is zero and (C^p)_kk = 0. If a > 0, then |(Cu)_k| = |a + sum_{j != k} C_kj u_j conj(u_k)|, and the variables u_j conj(u_k), j != k, are again independent and uniform. Lemma 1, scaled by a, gives
E|(Cu)_k|^p >= a^p (b/a^2)^{p-1} = a^{2-p} b^{p-1}.
Let mu be the spectral measure of C at e_k, a measure on [0,infinity). Hölder gives (C^p)_kk = ∫ t^p dmu = ∫ t^{2-p} (t^2)^{p-1} dmu <= a^{2-p} b^{p-1}. Sum over k. QED

*Proof of Theorem 1.* By polar decomposition of B* we may replace B by H = (BB*)^{1/2}: B = HV with V a partial isometry whose range is the range of H, so the norms l_2 -> l_p and the Schatten norms of B and H agree.
Let B = H be psd and nonzero, C = B^{2/(2-p)}, x = C^{p/2}u, T = Tr C^p = Tr B^r. Then Bx = Cu, because B = C^{(2-p)/2}. Also E|x|^2 = T, so E|x|^p <= T^{p/2}. By Lemma 2,
T <= E||Bx||_p^p <= ||B||^p E|x|^p <= ||B||^p T^{p/2},
so ||B|| >= T^{1/p-1/2} = T^{1/r}. For the subspace statement take B = P_E. QED

## Theorem 2 (real, p <= 4/3)

Write q = p' and s = p/(2-p), so 1 < s <= 2 and q/2 = s/(s-1). Let A be real psd. Zero diagonal entries give zero rows, so assume alpha_k = A_kk > 0. Put
Z = sum alpha_k^s, a_k = alpha_k^{(s-1)/2}, G_jk = A_jk/(alpha_j alpha_k)^{1/2}.
Let v be a centred Gaussian vector with covariance G, and z_k = a_k sign(v_k). Then ||z||_q^2 = (sum alpha_k^{(s-1)q/2})^{2/q} = Z^{1-1/s} always, and by Grothendieck's identity
E z^T A z = (2/pi) sum_jk A_jk a_j a_k arcsin G_jk.
Here A_jk and G_jk have the same sign and t arcsin t >= t^2, with t arcsin t = pi/2 at t = 1 (the diagonal). Let c = 2/pi and V = sum_jk A_jk^2 (alpha_j alpha_k)^{(s-2)/2}. The diagonal part of V is Z, so V >= Z, and
E z^T A z >= cV + (1-c)Z.
Since c >= 1/2 and V >= Z, with w = (Z/V)^{1/2} in (0,1],
c + (1-c)w^2 - w = (1-w)(c - (1-c)w) >= 0, so E z^T A z >= (VZ)^{1/2}.
Let R = diag(alpha_k^{(s-2)/4}) and A~ = RAR. Then ||A~||_{S_2}^2 = V. Hölder for Schatten norms applied to A = R^{-1} A~ R^{-1}, with 1/s = 1/2 + 1/t, t = 2s/(2-s), gives
||A||_{S_s} <= ||A~||_{S_2} ||R^{-1}||_{S_{2t}}^2 = V^{1/2} (sum alpha_k^{t(2-s)/2})^{1/t} = V^{1/2} Z^{1/s-1/2}
(for s = 2, R = I and this is trivial). So
||A : l_q -> l_p|| >= E z^T A z / Z^{1-1/s} >= V^{1/2} Z^{1/s-1/2} >= ||A||_{S_s}. QED

## Theorem 3 (real subspaces)

Let P be the orthogonal projection onto E, pi_k = P_kk <= 1, sum pi_k = d (drop zero rows). First let 2/q <= 2/pi and q <= 4, i.e. 4/3 <= p <= pi/(pi-1). As before, with a_k = pi_k^{1/2}, v Gaussian with covariance P_jk/(pi_j pi_k)^{1/2}, z = a sign(v):
E z^T P z >= c sum P_jk^2 + (1-c) sum pi_k^2 = d(c + (1-c)m), m = d^{-1} sum pi_k^2 in (0,1],
||z||_q^2 = (sum pi_k pi_k^{q/2-1})^{2/q} <= (d m^{q/2-1})^{2/q} = d^{2/q} m^{1-2/q},
by concavity of t^{q/2-1}. By concavity again m^{1-2/q} <= 1 - (1-2/q)(1-m) <= 1 - (1-c)(1-m) = c + (1-c)m, as 2/q <= c. So ||P : l_q -> l_p|| >= d^{1-2/q} = d^{2/p-1}, and L = ||P : l_2 -> l_p|| >= d^{1/p-1/2}.
For smaller p: if y in E is a unit vector and h_p = (1-p/2)^{-1} log sum |y_k|^p is the Rényi entropy of order p/2 of (y_k^2), then h_p is non-increasing in p. The case just proved gives y with h_{p_1} >= log d for p_1 = pi/(pi-1), so h_p >= log d for p <= p_1, which is the claim. QED

## What stays open, and why these methods stop

- Real scalars, 4/3 < p < 2, general matrices. With independent random signs in place of u, Lemma 2 is false: for a projection with constant diagonal 1-e and small off-diagonal entries, a heuristic first-order expansion gives E||Cu||_p^p / Tr C^p = 1 - (p-1)(2-p)e/2 + ..., which is below 1; `check_rows.py` confirms the failure numerically (ratios 0.990 to 0.994, standard error about 0.0002, for random real projections of size 40 and rank 32 or 36). Correlated signs would be needed.
- z = a sign(v) with fixed moduli gives, for such projections, 1-(1-2/pi)e against the required 1-(1-2/q)e, so it stops at q = pi.
- No counterexample was found or searched for beyond the scout's numerical work.

## Checks

`check.py` (this folder) tests numerically: Lemma 2 and its row version by Monte Carlo (random projections, Wishart, near-identity and near-coordinate matrices, sizes 2 to 8; minimum ratios 1.000 for sums and 0.994 for rows, the latter below 1 and attributed to sampling error, about 0.005; `check_rows.py` reruns Lemma 1 with 10^6 samples per case and the smallest deviation is -0.7 standard errors); the inequality (2) through psi (minimum ratio 1.001); and the exact expectations in Theorems 2 and 3 on 20000 random real matrices each (minimum ratio 1 up to rounding). These are sanity checks; the proofs do not use them. Nothing here has been formalized in Lean.

## Prior art

GitHub and the local trackers: nothing. Two web searches: only the paper itself. Zenodo, the Palomar registry and Semantic Scholar could not be reached, so novelty is not certain.

## References

- S. J. Szarek, P. Wolff, arXiv:2410.15118v2.
- Grothendieck's identity E sign(v_1)sign(v_2) = (2/pi) arcsin(E v_1 v_2) is standard.
