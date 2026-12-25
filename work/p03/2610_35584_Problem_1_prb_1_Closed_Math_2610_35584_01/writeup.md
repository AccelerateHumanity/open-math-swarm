# Phase-corrected gradients on W^{s,p}: the optimal range is s < 1 + 1/p (and s = 1 for p = infinity)

**Source.** L. E. Hientzsch, R. Scandone, R. Wegner, *Boundedness and continuity of phase-corrected gradients on Sobolev spaces*, arXiv:2610.35584v1, Problem 1. The paper settles p = 2 (bounded iff s < 3/2, Theorem 1.1) and says its method is not naturally applicable to p != 2.

**Status.** Proved, and checked in Lean 4 with Mathlib: `solution.lean`, accepted by the project checker with id `own_arXiv_2610_35584_Problem_1_b4f963f3` (axioms propext, Classical.choice, Quot.sound only). Written by an AI agent; no human has refereed it. The Lean proof of sufficiency is the shorter one below ("Sufficiency, the proof checked in Lean"). The earlier dyadic proof is kept as a second argument; it has not been checked in Lean. Problem 2 of the paper (continuity) is not treated.

## Statement

For psi in W^{1,1}_loc(R^d;C) let P be any measurable function with |P| = 1 and psi = |psi|P, and put G(psi) = conj(P) grad psi. Since grad psi = 0 a.e. on {psi = 0}, this does not depend on P and is the paper's phase-corrected gradient.

W^{s,p} is the Sobolev space for integer s and the Sobolev-Slobodeckij space for non-integer s: for s = m + t with 0 < t < 1, derivatives of order at most m lie in L^p and those of order m have finite seminorm
[F]_{t,p}^p = int int |F(x)-F(y)|^p |x-y|^{-d-tp} dx dy (usual Hölder seminorm if p = infinity).
The paper only writes the seminorm for p = 2; the reading for p != 2 is ours. For Bessel potential spaces H^{s,p} nothing is claimed.

**Theorem.** Let d >= 1, s >= 1, 1 <= p <= infinity. Then G is bounded from W^{s,p}(R^d;C) to W^{s-1,p}(R^d;C^d) if and only if

* p < infinity and s < 1 + 1/p, or
* p = infinity and s = 1.

For p < infinity, 0 < t < 1, tp < 1 and every psi in W^{1,1}_loc with grad psi in L^p we have [G(psi)]_{t,p} <= C(d,t,p) [grad psi]_{t,p}. If the condition fails there is one psi in C_c^infinity(R^d;R) with G(psi) not in W^{s-1,p}.

## Necessity

Let chi in C_c^infinity with chi = 1 on Q = [-1,1]^d, and psi(x) = x_1 chi(x). Then psi is in every W^{s,p}, and G(psi) = sign(x_1) e_1 a.e. on Q. Let t = s-1 > 0.

* p < infinity, tp >= 1, t < 1. For x with 0 < x_1 < 1/8 and |x_i| <= 1/2 (i > 1), the set {y : y_1 < 0, 2x_1 < |x-y| < 4x_1} lies in Q and has measure >= c x_1^d, so the y-integral in the seminorm is >= c x_1^{-tp}. This is not integrable at x_1 = 0.
* p < infinity, t >= 1. Then W^{t,p} is contained in W^{1,p}, but the distributional derivative of sign(x_1) in x_1 is twice surface measure on {x_1 = 0}, not a function. (The case p = 1, s = 2 is here.)
* p = infinity, t > 0. Elements of W^{t,infinity} have continuous representatives, sign(x_1) has none.

If p < infinity and s >= 1 + 1/p then tp >= 1, so all cases are covered.

## Sufficiency, the proof checked in Lean

Let 1 <= p < infinity, t = s-1 in (0,1/p), T = tp in (0,1), g_j the weak partial derivatives of psi. The case s = 1 is |G_i| <= |g_i|. No Poincaré inequality, no dyadic cubes and no slicing into lines by Fubini are needed. Names of the Lean lemmas are in brackets. C depends on d, t, p only.

**1. Translations** [`transl_grad`, `transl_line`]. For every h, psi(x+h) - psi(x) = int_0^1 h.g(x+rh) dr for a.e. x (test against C_c^infinity and use Fubini). In particular, for a.e. x and a.e. s > 0, psi(x+s e_j) - psi(x) = int_0^s g_j(x+r e_j) dr.

**2. Directional seminorm** [`slice`]. With Phi(h) = int |g(x+h)-g(x)|^p dx one has Phi(s e) <= 2^{p-1}(Phi(w) + Phi(s e - w)). Averaging over |w| < s gives

int_0^infinity Phi(s e) s^{-1-T} ds <= C int Phi(h) |h|^{-d-T} dh = C [g]^p.

**3. A Hardy type inequality** [`line_good`, `point_cmp`, `hardy_trunc`]. Fix j, write f = g_j, e = e_j, and for delta > 0 let rho = max(|psi|/|f|, delta) (rho = delta where f = 0). Then

X := int |f|^p rho^{-T} dx <= C [f]^p, with C independent of delta.

Put F = |f|^p rho^{-T} and A(x) = int_0^infinity |f(x+se)-f(x)|^p s^{-1-T} ds. Let M >= 12 and kappa = (4M)^{-p} M^{-T}/4. If A(x) >= kappa F(x), then F(x) <= A(x)/kappa. Otherwise put L = M rho(x). By Chebyshev and step 1, for s in a subset of (L/2, L] of measure at least L/4 and y = x+se,

|f(y)-f(x)| <= |f(x)|/(4M) and |psi(y)-psi(x)-s f(x)| <= rho(x)|f(x)|/2.

Since |psi(x)| <= rho(x)|f(x)|, this gives | |psi(y)|/|f(y)| - s | <= 3 rho(x). Hence rho(y) = |psi(y)|/|f(y)| lies between M rho(x)/4 and (3/2) M rho(x), |s - rho(y)| <= 12 rho(y)/M, and F(x)/(M rho(x)) <= 3*2^p M^T F(y)/rho(y). Therefore, for a.e. x,

F(x) <= A(x)/kappa + 12*2^p M^T int_0^infinity 1{|s-rho(y)| <= 12 rho(y)/M} F(y)/rho(y) ds, y = x+se.

Integrate in x and replace x by y = x+se for fixed s. The s-integral is at most 24/M, so X <= kappa^{-1} int A + 288*2^p M^{T-1} X. As T < 1, a large M makes the last factor at most 1/2. X is finite because rho >= delta and f is in L^p, so it can be absorbed. Step 2 bounds int A.

**4. Conclusion** [`phase_pt`, `hardy_ker`, `core`]. Let D(x,h) = int_0^1 sum_j |g_j(x+rh)-g_j(x)| dr. By step 1, |psi(x+h)-psi(x)| <= |h|(sum_j |g_j(x)| + D). With P = conj(psi)/|psi| (0 where psi = 0), |P(x+h)-P(x)| <= min(2, 2|psi(x+h)-psi(x)|/|psi(x)|), so

|G_i(x+h)-G_i(x)| <= |g_i(x+h)-g_i(x)| + 2D + 2d sum_j |g_j(x)| min(1, |h||g_j(x)|/|psi(x)|),

the minimum being 1 where psi(x) = 0. Take p-th powers and integrate against |h|^{-d-T}. The first term gives [g_i]^p, the second at most C sum_j [g_j]^p by Jensen and scaling in r. For the third, int |h|^{-d-T} min(1,|h|/R)^p dh = C R^{-T} (finite since 0 < T < p), and step 3 with delta -> 0 (Fatou) bounds it by C sum_j [g_j]^p. QED

## Sufficiency, second proof (dyadic, not checked in Lean)

For s = 1, |G(psi)| = |grad psi| a.e., so G is bounded for all p. Let now p < infinity, 0 < t, tp < 1; hence t < 1. Write f = grad psi in L^p, [f] = [f]_{t,p}, and assume [f] < infinity. C denotes constants depending only on d, t, p.

**Notation.** For a cube I with side l_I: f_I, psi_I are means over I, avg_I denotes the mean, and

* O_I = (avg_{x in I} avg_{y in I} |f(x)-f(y)|^p)^{1/p},
* A_I = avg_I |psi|,
* w_I = min(1, l_I |f_I| / A_I)^p (w_I = 1 if A_I = 0),
* mu_I = |I| l_I^{-tp}.

By Jensen, avg_I|f-f_I| <= (avg_I |f-f_I|^p)^{1/p} <= O_I, so (avg_I|f|^p)^{1/p} <= |f_I| + O_I.

**Grids.** Fix an integer K. For omega in [0,2^K)^d let D = D(omega,K) be the cubes of omega + 2^K Z^d + [0,2^K)^d and all their dyadic subcubes. All estimates are uniform in omega and K. The cubes with side 2^k are the grid of that size shifted by omega.

(1) sum_{I in D} mu_I O_I^p <= C [f]^p. Indeed mu_I O_I^p = l_I^{-d-tp} int_I int_I |f(x)-f(y)|^p. At each scale at most one cube contains both x and y, and then l_I sqrt(d) >= |x-y|; sum the geometric series.

### Step 1. Reduction to a sum over cubes

**Claim 1.** For every I, avg_I avg_I |G(x)-G(y)|^p <= C (O_I^p + |f_I|^p w_I), where G = conj(P) f.

Proof. |G(x)-G(y)| <= |f(x)-f(y)| + 2|f(x)-f_I| + |f_I| |P(x)-P(y)|. The first two terms contribute C O_I^p. For the third, if O_I >= |f_I| use |P(x)-P(y)| <= 2. Suppose O_I < |f_I|. By Poincaré with constant C_2 >= 1,

(avg_I |psi-psi_I|^p)^{1/p} <= C_2 l_I (|f_I|+O_I) <= 2 C_2 l_I |f_I|.

If A_I <= 4 C_2 l_I |f_I|, then w_I >= (4C_2)^{-p} and again |P(x)-P(y)| <= 2 suffices. Otherwise |psi_I| >= A_I - avg_I|psi-psi_I| >= A_I/2 > 0. With e = psi_I/|psi_I|, |P(x)-e| <= 2|psi(x)-psi_I|/|psi_I| a.e. (also where psi = 0, whatever P is there). So (avg_I|P-e|^p)^{1/p} <= 8 C_2 l_I|f_I|/A_I. Here l_I|f_I|/A_I < 1/(4C_2) < 1, so it equals w_I^{1/p}. QED

**Averaging over grids.** Let 0 < |x-y| < 2^K/(2d), and pick k <= K with 2^k/(4d) <= |x-y| < 2^k/(2d). For omega uniform, the scale-2^k grid separates x and y with probability at most sum_i |x_i-y_i| 2^{-k} <= d|x-y|2^{-k} <= 1/2. Hence |x-y|^{-d-tp} <= C E_omega sum_{I in D, x,y in I} l_I^{-d-tp}, and

(2) int int_{|x-y| < 2^K/(2d)} |G(x)-G(y)|^p |x-y|^{-d-tp} <= C E_omega sum_{I in D} mu_I (O_I^p + |f_I|^p w_I).

By (1), (2) and K -> infinity, it is enough to show

(3) X := sum_{I in D} mu_I |f_I|^p w_I <= C [f]^p + C 2^{-Ktp} ||f||_p^p.

### Step 2. The contraction lemma

Let delta = min(1-tp, (1-t)p) > 0, and let D_n(J) be the 2^{nd} dyadic subcubes of J of side 2^{-n} l_J.

**Lemma.** There is C_0 = C_0(d,p), and for each n >= 1 an eps = eps(n,d) > 0, such that O_J <= eps |f_J| implies

sum_{I in D_n(J)} mu_I |f_I|^p w_I <= C_0 (n+1) 2^{-n delta} mu_J |f_J|^p w_J.

Proof. Put b = f_J, l = l_J, lambda = 2^{-n} l. If b = 0, then f = 0 on J and both sides vanish. Let b != 0, let c_J be the centre of J, and

A(x) = psi_J + b.(x-c_J) (bilinear product), phi = psi - A.

phi has mean 0 on J and gradient f-b, so by the L^1 Poincaré inequality avg_J|phi| <= C_1 l eps |b|. Take eps = 2^{-n(d+1)}/(8(1+C_1)). For I in D_n(J), averages over I are at most 2^{nd} times averages over J, so

avg_I|phi| <= lambda|b|/8, |f_I-b| <= |b|/8, avg_J|phi| <= l|b|/8.

With alpha_I = avg_I|A| and alpha_J = avg_J|A| this gives

(4) w_I^{1/p} <= 2 min(1, lambda|b|/alpha_I), w_J^{1/p} >= (1/2) min(1, l|b|/alpha_J).

First part: if alpha_I <= lambda|b| it is trivial; otherwise A_I >= (7/8) alpha_I and lambda|f_I|/A_I <= (9/7) lambda|b|/alpha_I. Second part: A_J <= alpha_J + l|b|/8, so l|b|/A_J is at least 8/9 if alpha_J <= l|b| and at least (8/9) l|b|/alpha_J otherwise.

Let u(x) = |A(x)|/(l|b|), which is Lipschitz with constant 1/l, so it varies by at most sqrt(d) on J. Let U = avg_J u = alpha_J/(l|b|). Note lambda|b|/alpha_I = 2^{-n}/avg_I u.

*Case U >= 2 sqrt(d).* Then u >= U/2 on J, so w_I^{1/p} <= 4 * 2^{-n}/U, while w_J^{1/p} >= 1/(2U). So w_I <= 8^p 2^{-np} w_J. As sum_I mu_I = 2^{ntp} mu_J, the left side is at most (9/8)^p 8^p 2^{-n(1-t)p} mu_J |b|^p w_J.

*Case U < 2 sqrt(d).* Then w_J >= (4 sqrt(d))^{-p}. Put T = 2^n avg_I u. For x in I, u(x) <= avg_I u + 2^{-n} sqrt(d), so 1 + 2^n u(x) <= (2+sqrt(d)) max(1,T). Since p >= 1,

min(1,1/T)^p <= min(1,1/T) <= (2+sqrt(d)) / (1+2^n u(x)) for x in I.

Hence sum_I |I| w_I <= 2^p (2+sqrt(d)) int_J dx/(1+2^n u(x)).

One of v = Re b, v = Im b has |v| >= |b|/sqrt(2), and some coordinate has |v_i| >= |v|/sqrt(d). Since |A| is at least the absolute value of its real (or imaginary) part, a real affine function with slope v, the set {u <= tau} meets each line parallel to e_i in a set of length at most 2 sqrt(2d) tau l. So |{x in J : u(x) <= tau}| <= min(1, g tau)|J| with g = 2 sqrt(2d), and

int_J dx/(1+2^n u) = int_0^infinity |{u <= tau}| 2^n (1+2^n tau)^{-2} dtau <= |J| ( g 2^{-n} log(1+2^n) + 2^{-n} ) <= (g+1)(n+1) 2^{-n} |J|.

Multiplying by (9/8)^p |b|^p lambda^{-tp} = (9/8)^p |b|^p 2^{ntp} l^{-tp}, the left side is at most C (n+1) 2^{-n(1-tp)} mu_J |b|^p w_J. QED

### Step 3. Conclusion

Fix n = n(d,t,p) with C_0 (n+1) 2^{-n delta} <= 1/2, and eps = eps(n,d). If O_J > eps|f_J| then, as w_I <= 1,

sum_{I in D_n(J)} mu_I|f_I|^p w_I <= 2^{ntp} l_J^{-tp} int_J |f|^p <= 2^{ntp} mu_J (|f_J|+O_J)^p <= C mu_J O_J^p.

Together with the Lemma, for every J in D,

sum_{I in D_n(J)} mu_I|f_I|^p w_I <= (1/2) mu_J|f_J|^p w_J + C mu_J O_J^p.

Let X_N be the sum X restricted to l_I >= 2^{-N}. It is finite, since each of its finitely many scales contributes at most 2^{-ktp}||f||_p^p (side 2^k). Cubes with l_I <= 2^{K-n} have an ancestor J in D n generations up; the remaining n scales contribute at most C 2^{-Ktp}||f||_p^p. Summing over J and using (1),

X_N <= C 2^{-Ktp}||f||_p^p + (1/2) X_N + C[f]^p.

Absorb X_N and let N -> infinity to get (3). Letting K -> infinity in (2), by monotone convergence, [G]_{t,p}^p <= C[f]_{t,p}^p. With ||G||_p = ||f||_p this proves boundedness for all 1 <= s < 1+1/p. QED

## Checks

`check.py` tests numerically, for affine psi in d = 1, 2, that the ratio of the two sides in the Lemma stays bounded in n (largest value seen 1.54, without C_0), and in d = 1 the discrete form of (3) on random data and on a straight line through 0. Random data showed no systematic growth. For the line the ratio keeps growing on the tested grids when tp = 1.1 (37, 76, 128), as it should, and rises ever more slowly when tp = 0.3. At tp = 0.8 it is still rising on these grids (for example 20, 31, 42 at p = 1), consistent with a slowly convergent geometric series but not evidence by itself. These are sanity checks and not part of the proof.

## What remains uncertain

* No human referee. The Lean file proves the statement as formalized there: norms with value infinity outside the space, the sum of the component norms on C^d-valued functions, and the Slobodeckij reading for p != 2.
* Prior art: the source (Sections 1.1-1.6, the rest only searched for remarks on p != 2), web search and the local tracker lookup were used and showed no earlier solution. Zenodo, Palomar and citation indices could not be opened; GitHub issue search was partly rate-limited.
* Not covered: continuity (Problem 2), and H^{s,p} or general Besov scales.

## References

1. Hientzsch, Scandone, Wegner, arXiv:2610.35584 (Sections 1.1-1.6 read).
2. Bourdaud-Meyer and Oswald, boundedness of u -> |u| for s < 1+1/p, known to us only through [1] and search extracts; not used in the proof.
