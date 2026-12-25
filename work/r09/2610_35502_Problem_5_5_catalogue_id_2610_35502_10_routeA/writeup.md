# A bound for Fav(G_n(K)) that is uniform in K

**Source.** D. Dabrowski, *Survey on Favard length and rectifiability*, arXiv:2610.35502, Problem 5.5:
"Is it possible to estimate from above Fav(G_n(K)) in terms of n?"

**Verdict.** Claimed proof, positive answer. No counterexample exists, although this route set out to find one.
The proof is on paper and has not been accepted by the Lean checker or read by a human expert.

**Theorem.** Let phi(n) = sup Fav(G_n(K)) over all sequences K of integers k_j >= 2. Then phi(n) -> 0.

So Fav(G_n(K)) <= phi(n) for all K and n. In particular the bound for constant k_j = K does not depend on K.
The proof uses compactness and gives **no rate**; the lower bound known from the paper is phi(n) >~ 1/n.

## 0. Conventions

e(x) = exp(-2 pi i x); ||x|| is the distance to the nearest integer; |.| is length; "level a" is the step
G_{a-1} -> G_a, with ratio k_a. r_a = (k_1...k_a)^{-2}, so G_a consists of 1/r_a squares of side r_a.
pi_t(x,y) = x + t y.

G_n(K) is, up to translation, invariant under x -> -x, y -> -y and x <-> y (G(k) is, and the corners of G_n(K) form a
product set P x P with P symmetric up to translation). Hence, with t = tan(theta), 0 <= theta <= pi/4,

    Fav(G_n) = (1/pi) int_0^pi (length in direction theta) dtheta <= (4/pi) int_0^1 |pi_t G_n| dt.     (0)

Also |pi_t G_n| <= 1+t <= 2, and G_{n+1} is contained in G_n.

**Window bound.** For 0 <= a < b <= n and every direction,
|pi G_n(K)| <= |pi G_{b-a}(k_{a+1},...,k_b)|. (W)
Indeed G_b is the union of 1/r_a translates of the r_a-scaled copy of G_{b-a}(k_{a+1},...,k_b); add the lengths.

## 1. Windows with bounded ratios

**Lemma 1.** For every q >= 2, sup{ Fav(G_b(K)) : 2 <= k_1,...,k_b <= q } -> 0 as b -> infinity.

Proof. Otherwise there is c > 0 such that for every b there is a word in {2..q}^b with Fav >= c. These words are
closed under prefixes (G_{b+1} is inside G_b), so by Koenig's lemma there is an infinite K with Fav(G_b(K)) >= c for all b.
Let G = intersection of the G_b. It is compact with H^1(G) finite (covers by 1/r_b squares of side r_b), and G = C x C
with |C| <= prod k_j^{-1} = 0. So two different projections of G are null, hence G is purely unrectifiable
(two-projection theorem), and by the Besicovitch projection theorem |pi G| = 0 for almost every direction. By compactness
|pi G_b| -> |pi G| = 0 for these, and Fav(G_b) -> 0 by bounded convergence: contradiction. []

**Reduction.** Suppose phi(n) does not tend to 0. phi is nonincreasing, so there is e0 > 0 and for each n a sequence K with
Fav(G_n(K)) >= e0. Given q, Lemma 1 gives b with sup < e0 for words bounded by q; by (W) every window of b
consecutive levels among the first n contains a level with k_a > q. As n is arbitrary, it suffices to prove:

**Proposition 2.** For every e0 > 0 there are kappa and N such that Fav(G_n(K)) < e0 whenever at least N of the levels
1..n have k_a >= kappa.

## 2. The fluctuation lemma

**Lemma 3 (matching).** For N >= 1 and zeta > 0 there is eps > 0 such that: if P_1..P_N, R_1..R_N are real and
|sum_i e(l P_i) - sum_i e(l R_i)| <= eps for l = 1..N, then some permutation s has ||P_{s(i)} - R_i|| <= zeta for all i.

Proof. The best matching distance is continuous on the compact space (R/Z)^{2N}. If all N power sums agree, Newton's
identities make the two monic polynomials with these unimodular roots equal, and the distance is 0. So the distance vanishes on
the common zero set of the power sum differences; use compactness. []

**Lemma 4.** Let M >= 1, 0 < delta < 1, eta > 0. There are delta' > 0 and kappa_1 such that for every integer k >= kappa_1
there is a set B_k in [0,1] with |B_k| <= eta and the following property. Let t in [0,1] \ B_k, 1 <= N <= M,
let J_1..J_N be sets of consecutive integers in [0,k-1] with h_Q = #J_Q >= delta k, and let theta_1..theta_N be real. Put

    A_m = (1/k) sum_Q e(m theta_Q) sum_{j in J_Q} e(m t j).

Then |A_m| >= delta' for some integer m with 1 <= m <= k/26.

Proof. *Constants, all independent of k*, chosen in this order: c' = 1/(26 M (1+M!)); X >= 1/c' with 2/(c'X) <= eta/2;
A = M! X M + 1; e5 in (0,1) with 4 A e5 <= eta/2; zeta' in (0,1/2) with 2A zeta'/delta < e5; zeta = zeta'/(2 M M!);
eps from Lemma 3 (the smallest value for N = 1..M); delta' with 2 pi M (1+M!) X delta' < eps.
kappa_1 is large (k > 2X, c'k >= 1, 2A zeta'/(delta k) < 1).

*Bad set.* B_k consists of the rational t and the t for which
(i) ||qt|| <= 1/(c'k) for some 1 <= q <= k/X, or (ii) ||ht|| <= e5/k for some 1 <= h <= 2Ak.
For fixed h, |{t in [0,1]: ||ht|| <= s}| <= 2s. So |B_k| <= 2/(c'X) + 4 A e5 <= eta.

*Two frequencies.* Let t be outside B_k and p_n/q_n its convergents, q_n <= c'k < q_{n+1}. Then ||q_n t|| < 1/(c'k), so
q_n > k/X > 1 by (i), hence n >= 1, and ||q_{n-1} t|| < 1/q_n < X/k. With m_1 = q_n, m_2 = q_{n-1} and n_1, n_2 the numerators:

    1 <= m_i <= c'k,  b_i := m_i t - n_i,  |b_i| <= X/k,  m_1 n_2 - m_2 n_1 = +-1.

*Matching.* Suppose |A_m| < delta' for all 1 <= m <= k/26. Write J_Q = {p_Q,...,p_Q+h_Q-1}, P_Q = theta_Q + t p_Q,
R_Q = P_Q + t h_Q. Multiplying by 1 - e(mt) telescopes the inner sums:

    k (1 - e(mt)) A_m = sum_Q e(m P_Q) - sum_Q e(m R_Q).

For 0 <= s <= M! put f_s = m_1 + s m_2. For 1 <= l <= N the frequency m = l f_s satisfies m <= M(1+M!)c'k = k/26 and
||mt|| <= M(1+M!)X/k, so the right side is at most 2 pi M(1+M!) X delta' < eps in absolute value. By Lemma 3 (applied to
f_s P_Q and f_s R_Q) there is a permutation sigma_s with ||f_s (R_Q - P_{sigma_s(Q)})|| <= zeta for all Q.
There are M!+1 values of s and at most M! permutations, so sigma_s = sigma_{s'} =: sigma for some s < s'. Let D = s'-s, 1 <= D <= M!.
From D m_2 = f_{s'} - f_s and D m_1 = s' f_s - s f_{s'},

    || D m_i (R_Q - P_{sigma(Q)}) || <= 2 M! zeta   for all Q, i = 1,2.

Sum over one cycle of sigma: the P's telescope and sum (R_Q - P_{sigma(Q)}) = sum (R_Q - P_Q) = tH, H = sum of h_Q over the cycle,
so H is an integer with delta k <= H <= Mk, and ||D m_i t H|| <= 2 M M! zeta = zeta'. As m_i t = b_i mod 1,

    D b_i H = a_i + O(zeta'),  a_i integers, |a_i| <= M! (X/k) M k + 1 = A.      (O with constant 1)

*Contradiction.* If a_1 = a_2 = 0 then ||m_1 t|| <= |b_1| <= zeta'/(delta k) < e5/k with 1 <= m_1 <= k, against (ii).
Otherwise DH |a_2 b_1 - a_1 b_2| <= 2A zeta', so |a_2 b_1 - a_1 b_2| <= 2A zeta'/(delta k) < e5/k.
Let h = a_2 m_1 - a_1 m_2, |h| <= 2Ak; then a_2 b_1 - a_1 b_2 = ht - (a_2 n_1 - a_1 n_2).
If h != 0 this gives ||ht|| < e5/k, against (ii). If h = 0, the integer a_2 n_1 - a_1 n_2 has absolute value < 1, so it is 0;
together with a_2 m_1 - a_1 m_2 = 0 and determinant +-1 this forces a_1 = a_2 = 0, a contradiction. []

## 3. The potential

Fix t in [tau,1]. Let rho(u) = |{v in [0,1] : 0 <= u - tv <= 1}| = min(1, u/t, (1+t-u)/t) on [0,1+t] (0 elsewhere): the density of the
image under pi_t of the uniform probability on [0,1]^2. It is 1/t-Lipschitz and rho <= 1. Let f_a be the density of the
image of the uniform probability on G_a. A square Q of generation a has mass r_a, and with x_Q the image of its
lower left corner,

    f_a(x) = sum_Q rho((x - x_Q)/r_a),  int f_a = 1,  {f_a > 0} = pi_t G_a up to a null set.

Let Phi(s) = s/(1+s) (concave, increasing, 1-Lipschitz on [0,infinity)) and I_a = int Phi(f_a), so 0 <= I_a <= 1.

**Lemma 5.** There is an absolute C such that for a <= b, k = k_a:  I_b <= I_{a-1} + C/(tau sqrt k).
Moreover, let e in (0,1), eta > 0. There are gamma > 0 and kappa_2, depending on e, eta, tau only, and for each k >= kappa_2 a set
B_k in [0,1], |B_k| <= eta, such that if k = k_a >= kappa_2, t in [tau,1] \ B_k and |pi_t G_b| >= e, then

    I_b <= I_{a-1} - gamma + C/(tau sqrt k).

Proof. Write r = r_{a-1}, f = f_{a-1}, g = f_b, L = floor(sqrt k). C denotes absolute constants. Cut R into half-open intervals J of length L r/k.
For the squares Q of generation a-1 let I_Q = [x_Q, x_Q + (1+t) r]. Call J *clean* if each I_Q contains J or misses it, and
let N_J be the number of I_Q containing J. There are 1/r squares, so the unclean J have total length <= (2/r)(Lr/k) <= 2/sqrt k.
Also sum over clean J of N_J |J| <= (1+t) <= 2.

*Mass of g on a clean J.* Let I_Q contain J, let u_Q be the centre of J in the coordinate u = (x-x_Q)/r, and
J_Q = {0 <= j <= k-1 : 0 <= u_Q - tj/k <= 1}, a set of consecutive integers with |#J_Q - k rho(u_Q)| <= 2.
The children of Q are indexed by (i,j), start at p_{ij} = x_Q + r(i+tj)/k and have mass r/k^2. The part of g in each is the same
probability density nu, translated, times r/k^2, supported on an interval of length (1+t) r/k^2 <= 2r/k^2 <= r/k.
For an integer m >= 0 consider c_m = (1/|J|) int_J g(x) e(m k x/r) dx. A child inside J contributes

    (1/(kL)) nu_m e(m k x_Q/r) e(m t j),   nu_m = int nu(y) e(m k y/r) dy,

since e(mi) = 1. For fixed j, exactly L integers i in Z have p_{ij} in J, at most one such child sticks out of J, and at
most one other meets J. These i satisfy 0 <= i <= k-1 for all of them if j is in J_Q and for none if not, except for those j with
|k u_Q - tj| <= L+2 or |k u_Q - tj - k| <= L+2; there are at most C L/t of them, each causing an error of at most L children.
So, for the contribution of Q, replacing the children by "L children for each j in J_Q" costs at most
(1/(kL)) (Ck + C L^2/t) <= C/(tau sqrt k). Hence, with theta_Q = k x_Q/r and A_m as in Lemma 4,

    | c_m - nu_m A_m | <= C N_J/(tau sqrt k)   for every m >= 0.                                        (1)

For m = 0: nu_0 = 1 and A_0 = sum #J_Q/k = sum rho(u_Q) + O(N_J/k), and f varies on J by at most N_J L/(k tau).
So the averages gbar, fbar over J satisfy |gbar - fbar| <= C N_J/(tau sqrt k), and |f - fbar| <= C N_J/(tau sqrt k) on J.

*Monotonicity.* On clean J, Jensen gives avg_J Phi(g) <= Phi(gbar) <= Phi(fbar) + |gbar-fbar| <= avg_J Phi(f) + C N_J/(tau sqrt k).
Multiply by |J| and add: clean J give an error <= C/(tau sqrt k); on unclean J use 0 <= Phi <= 1. This is the first claim.

*Gain.* For concave Phi as above the exact identity
Phi(gbar) + Phi'(gbar)(g-gbar) - Phi(g) = (g-gbar)^2 / ((1+gbar)^2 (1+g)) and Cauchy-Schwarz,
(avg|g-gbar|)^2 <= avg((g-gbar)^2/(1+g)) (1+gbar), give

    Phi(gbar) - avg_J Phi(g) >= (avg_J |g-gbar|)^2 / (1+gbar)^3.                                     (2)

Put M = ceil(16/e), delta = e/32 and take B_k, delta' from Lemma 4 with this M, delta, eta. Call a clean J *good* if 1 <= N_J <= M and
rho(u_Q) >= 2 delta for all I_Q containing J. On a good J, #J_Q >= 2 delta k - 2 >= delta k (k large), so for t not in B_k some
1 <= m <= k/26 has |A_m| >= delta'. The support of nu starts at 0 and has length <= 2r/k^2, so |nu_m - 1| <= 4 pi m/k < 1/2 and |nu_m| >= 1/2.
Since |J| is L periods of e(mkx/r), c_m is also the coefficient of g - gbar. By (1), for k large,
avg_J|g-gbar| >= |c_m| >= delta'/2 - CM/(tau sqrt k) >= delta'/4. Also gbar <= N_J + 1 <= M+1 for k large.
By (2) the gain on J is at least gamma_1 = (delta'/4)^2/(M+2)^3.

*Good J fill length e/2.* pi_t G_b lies in pi_t G_{a-1} = union of the I_Q, so |union I_Q| >= e. Remove: unclean J (<= 2/sqrt k);
clean J with N_J > M (<= 2/M <= e/8); clean J having some Q with rho(u_Q) < 2 delta. In the last case rho(u) < 2 delta + 1/(t sqrt k) for all points of J,
which for a given Q has length <= 2t(2 delta + 1/(t sqrt k)) r; over 1/r squares this is <= 4 delta + 2/sqrt k = e/8 + 2/sqrt k.
For k large at least e/2 remains, covered by good J. So gamma = gamma_1 e/2 works. []

## 4. Proof of Proposition 2

Choose e, tau, eta > 0 with (4/pi)(e + 2 tau + 4 eta) < e0, then gamma, kappa_2 from Lemma 5, then kappa >= kappa_2 with
C/(tau sqrt kappa) < gamma/4, then N > 4/gamma. Let a_1 < ... < a_N be levels in 1..n with ratio k >= kappa.
Let Z be the set of t in [tau,1] lying in B_{k_{a_i}} for more than N/2 of the i. By Fubini |Z| N/2 <= N eta, so |Z| <= 2 eta.
Let t be in [tau,1] \ Z and suppose |pi_t G_n| >= e. Then |pi_t G_b| >= e for all b <= n. Apply Lemma 5 for i = 1..N with a = a_i and b = a_{i+1} - 1
(b = n for i = N): the terms telescope, and at least N/2 of the i have the gain. So
0 <= I_n <= 1 - (N/2) gamma + N gamma/4 = 1 - N gamma/4 < 0, a contradiction.
Hence |pi_t G_n| < e for t in [tau,1] \ Z, and by (0) Fav(G_n) <= (4/pi)(e + 2 tau + 2 * 2 eta) < e0. []

With the reduction in Section 1 this proves the Theorem.

## 5. Numerical checks (evidence only)

* `check.py`: (W) on 3000 random words (no violation); I_n decreased at every step for all sampled slopes and 5 words;
  the error in (1), times sqrt k, was 0.34, 0.17, 0.10 for k = 100, 400, 1600 (one parent square).
* `check_lemma.py`: Lemma 4 with delta = 1/10 on 60 random slopes. For N = 1 (minimum over all h) and N = 2 (random search over the
  configurations, so only an upper bound for the minimum) the quantiles in t of min max_m |A_m| show no decay from k = 400 to k = 25600.
  The values are small (N = 1, frequencies up to k/26: 5% quantile between 1e-5 and 5e-5), so constants from this proof would be very poor.
* The planned counterexample search was not carried out beyond this, because the proof was found first.

## 6. What remains uncertain

* Nobody but the author (an AI agent) has checked the proof. The parts most worth checking are the error count leading to (1) and Lemma 4.
* Cited, not proved: the Besicovitch projection theorem and the two-projection theorem (used only in Lemma 1), best approximation
  properties of continued fractions, Newton's identities.
* The function phi is not made explicit. The question "estimate in terms of n" is answered in the sense that a bound tending to 0 exists; a rate is not given.
* Lean: `draft.lean` contains the statement and compiles, with `sorry` in place of the proof. Nothing is formally verified.
* Prior art: two GitHub issue searches by content and the search by paper number failed (rate limit); Zenodo, Palomar and Semantic Scholar
  are blocked here; three web searches (extracts only) found no solution.
* Route B is developing a different proof through a monotone potential; its unfinished files were seen after this argument was found
  and are not used here.

## References

* D. Dabrowski, Survey on Favard length and rectifiability, arXiv:2610.35502, Problem 5.5 (relevant pages read).
* K. Falconer, The Geometry of Fractal Sets, Theorem 6.10 and the projection theorem (as cited in the survey; not opened).
