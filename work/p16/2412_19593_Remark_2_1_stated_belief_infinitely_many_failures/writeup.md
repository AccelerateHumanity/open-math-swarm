# Only finitely many of the polynomials B_n(q) fail to be unimodal

**Source.** N. Chapelier-Laget, J. Fromentin, *A counterexample to a Brenti-Carnevale conjecture*,
arXiv:2412.19593v1, Remark 2.1: "We actually believe that there are infinitely many integers n such that
B_n(q) is not unimodal. It would be very interesting to characterize (if true) those numbers."

**Setting.** For w in S_m let L(w) = #{(i,j): i<j, w(i)>w(j), j-i odd}, P_m(q) = sum_w q^{L(w)} = sum_k a_k q^k.
The paper's B_n is P_{n+1}. The paper reports a check for n <= 17, with failures exactly at n = 3 and n = 11.

**Verdict: the belief is false.**

> **Theorem.** There is m_0 such that P_m is unimodal for every m >= m_0. Hence only finitely many B_n are not unimodal.

The threshold m_0 is not computed; the constants below would make it astronomically large. So the theorem
does **not** prove that n = 3 and n = 11 are the only failures. That remains open; it is confirmed here by exact
computation in the range given in Section 9.

Status of the argument: proof written and checked by its (AI) author, with numerical tests of the deterministic lemmas
(`lemma_checks.py`). It has not been refereed and it is not formalized; `draft.lean` contains only the statement and the
reduction to "unimodal for all large n", which is left as `sorry`.

## 0. Conventions and plan

N = floor(m^2/4) is the maximum of L. Replacing w(i) by m+1-w(i) gives a_k = a_{N-k}. So it suffices to show

  (*) a_k <= a_{k+1} for all 0 <= k <= (N-1)/2.

P is the uniform probability on S_m, so P(L=k) = a_k/m!. Put A_x = #{w: L(w) <= x} for real x, and D = k/m.
C, c > 0 are universal constants that may change from line to line. "m large" depends only on constants already fixed.
We often use uniform reals U_1,...,U_m in [0,1] instead of w (w = relative order). Ent(Q|P) is relative entropy.
Two standard facts:

* (DP) if Q(E) = q, then Ent(Q|P) >= q log(1/P(E)) - log 2. For q >= 1/2: P(E) >= exp(-2Ent(Q|P) - 2log 2).
* (McD) if one coordinate changes f(U) by at most d_p, then P(f - Ef >= u) <= exp(-2u^2/sum d_p^2).
  For L all d_p <= m/2, so sum d_p^2 <= m^3/4.

Three ranges are treated: **A** (k <= C_2 m, Section 6), **B** (C_2 m <= k <= N/2 - m^{1.55}, Section 7),
**C** (the centre, Section 8). C_2 is a universal constant fixed in Section 7; Section 6 works for any constant.

Remark. The device of exchanging the entries at positions i and i+2 changes L by 0 or 2, never by 1, so it says
nothing about characters near t = pi. We use another one: *given the values at the even positions, L is a
sum of independent functions of the values at the odd positions.*

## 1. Displacement

**(1.1)** inv(w) <= 5 L(w), and sum_p |w(p)-p| <= 2 inv(w) <= 10 L(w).

The second bound is the Diaconis-Graham inequality. For the first, let (i,j) be an inversion with d = j-i even. For each of
the d/2 midpoints r with r-i odd, w(i)>w(r) or w(r)>w(j). So at least d/4 of them satisfy the first, or at least d/4 the second.
In the first case let n_i = #{r>i: r-i odd, w(r)<w(i)} and let D_i be the largest such d for this i; then n_i >= D_i/4, and
at most D_i/2 <= 2n_i values of j occur. Summing over i gives at most 2L inversions of the first kind; likewise
2L of the second. So inv <= L + 4L.

## 2. Squeezing: A does not grow too fast

**Lemma 2.** There are universal rho_0, C such that for 1 <= D = k/m <= m/8 and 1/m <= rho <= rho_0:
A_{(1+rho)k} <= A_k exp(C rho log(1/rho) m).

*Proof.* Let L(w) <= k_1 = (1+rho)k and g = ceil(4 rho m) <= 5 rho m. For i <= floor(m/2) let t_i be the number of odd inversions
involving position 2i-1 or 2i. Then sum t_i >= L(w). Let I be the g indices with largest t_i (fixed tie-break): sum_I t_i >= (2g/m)L(w),
and each inversion is counted at most twice, so deleting the positions 2i-1, 2i, i in I, destroys at least (g/m)L(w) odd inversions.
Parities of the distances between the remaining positions do not change. So the standardized remaining word w° in S_{m-2g} has
L(w°) <= (1-g/m)k_1. Append as a direct sum blocks with sizes in [beta/2, beta], beta = min(floor(D),2g), of total size 2g, carrying
arbitrary permutations. They add at most 2g*beta/4 <= gD/2 = (g/2m)k. The result has L <= k(1 + rho - g/m + g/2m) <= k.

There are at least (beta/2e)^{2g} choices for the blocks, and beta >= 4 rho D. Conversely, given the result, w is determined by I
(at most (em/g)^g choices) and by the values at the deleted positions, i.e. by integers d_p = w(p)-p with sum |d_p| <= 10k_1 <= 20k:
at most 2^{2g} binom(20k+2g,2g) <= (60k/g)^{2g} <= (15D/rho)^{2g} choices. Hence
A_{(1+rho)k} (2 rho D/e)^{2g} <= A_k (em/g)^g (15D/rho)^{2g}, and D cancels: the ratio is at most (C/rho)^{5g}. QED

## 3. Growth of A, first range

Put C_1 = 14000, delta_0 = 1/6000.

**Lemma 3.** If 2 <= D = k/m <= delta_0 m, rho <= 1/8 and rho m >= C_1, then A_{(1-rho)k} <= A_k exp(-rho m/(2C_1)).

*Proof.* First let L(w) <= k, 1 <= D <= delta_0 m, 1 <= g <= m/4, W = ceil(2700 D) <= m/2. Choose a set J of g positions, at most one from each pair
{2i-1,2i}: N_J = binom(floor(m/2),g)2^g choices. Delete the entries at J and reinsert them in increasing order of position. When p is inserted, let p° be
the number of entries present before p; give the new entry a rank r (= number of present entries below it) with |r-p°| <= W. There are at least W
choices each time.

*Inversions added.* Let X_p be the number of present entries before p of rank >= p° (ranks from 0). If I_1 and I_2 count the
inversions of the new entry with earlier and later positions, then I_1 <= X_p + |r-p°| and I_2 = I_1 + r - p°. So at most 2X_p+3W are added.
For a word and a cut at p let cross be the number of entries before the cut whose rank is at least the number of entries before the
cut. Checking the four cases (before/after the cut, low/high) shows that deleting an entry never increases cross, and
inserting an entry before p with rank r' raises cross by at most 1, and only if r' exceeds the number c of present entries before p. For an entry inserted
earlier at p_j < p this forces fewer than W positions outside J between p_j and p; since J contains at most one position of each pair {2i-1,2i}, there are
then fewer than W elements of J strictly between, so at most W such j. Thus X_p <= cross_w(p) + W, where cross_w(p) = #{q<p: w(q) >= p}.
Now sum_p cross_w(p) <= sum|w(q)-q| <= 10k and sum_p inv_w(p) = 2inv(w) <= 10k, where inv_w(p) is the number of inversions
involving p. For random J each position is chosen with probability at most 2g/m, so by Markov at least half of the J satisfy
sum_J cross_w <= 80gD and sum_J inv_w <= 80gD. For these the new word w' has L(w') <= k + (160D+5W)g <= k + C_1 gD.

*Counting.* Given w' and J, the word w is determined by the old ranks. In each subword the old rank differs from p° by at most the number of
inversions involving p, so the differences have absolute sum <= 80gD: at most 2^g binom(80gD+g,g) <= (450D)^g possibilities. Hence
A_{k+C_1 gD} >= (1/2)(W/450D)^g A_k >= 3^g A_k >= e^g A_k.

Apply this to k' = (1-rho)k, D' = k'/m, g = floor(rho k/(C_1 D')) >= rho m/(2C_1). QED

## 4. Growth of A, second range

Let h_0 = N/2 - k.

**Lemma 4.** For each small rho_1 there are c > 0 universal and m_1(rho_1) such that for m >= m_1, k >= delta_0 m^2, h_0 >= m^{1.55} and
rho_1 h_0 <= h <= c h_0:  A_{k-h} <= 8 A_k exp(-c h h_0/m^3).

*Proof.* (a) *P(L <= k) >= exp(-C_3 h_0^2/m^3).* Suppose h_0 <= m^2/200. Give U_p the density 1+kappa c'_p(2x-1), c'_p = (2p-m-1)/m, kappa = 100h_0/m^2 <= 1/2. Since
int_{x>y}(2x-1) = 1/6, int_{x>y}(2y-1) = -1/6 and int_{x>y}(2x-1)(2y-1) = 0, for p<q exactly P(U_p>U_q) = 1/2 - kappa(q-p)/(3m). So
EL = N/2 - (kappa/3m) sum_{d odd} d(m-d) <= N/2 - kappa m^2/36 + kappa/3 <= N/2 - 2.5h_0. By (McD) L <= N/2 - h_0 with probability >= 1/2, and the entropy is
at most sum_p kappa^2 c'_p{}^2/3 <= C h_0^2/m^3. Use (DP), and h_0^2/m^3 >= m^{0.1}. If h_0 > m^2/200, direct sums of blocks of size about delta_0 m have
L <= delta_0 m^2 and probability >= e^{-Cm}.

(b) Let B = {L <= k-h}, M_1(U) = N + sum_p c_p(U_p-1/2), c_p = #{q>p: q-p odd} - #{q<p: p-q odd}. Note |c_p| <= m/2. Fix K with 32K^2 >= C_3+8. By Hoeffding
P(M_1 > N+2K h_0) <= exp(-32K^2 h_0^2/m^3) <= P(L<=k) exp(-8h_0^2/m^3). If B' = B ∩ {M_1 <= N+2K h_0} has P(B') < P(B)/2, the lemma follows. Otherwise let U
be uniform on B' and let T arise from U by replacing each coordinate, independently with probability rho, by a fresh uniform one. Resampling one endpoint
of a pair p<q gives an inversion with probability 1-U_q or U_p, so
E[L(T)|U] = (1-rho)^2 L(U) + rho(1-rho)M_1(U) + rho^2 N/2 <= k - h + rho h_0(2K+4) for h <= h_0. Take rho = h/((2K+5)h_0). Then
E[L(T)|U] <= k - rho h_0, and by (McD) L(T) <= k with probability q >= 1 - exp(-8 rho^2 h_0^2/m^3) >= 1 - rho/4 for m large (rho is bounded
below and h_0^2/m^3 >= m^{0.1}).

Given the resampled set, T has the marginal of U on the other coordinates times uniform. Convexity of entropy and Han's inequality for relative entropy
with respect to a product measure give Ent(T) <= (1-rho)Ent(U) = (1-rho)E, E = log(1/P(B')). By (DP),
q log(1/P(L<=k)) <= (1-rho)E + log 2, so log(1/P(L<=k)) <= (1-rho/2)E + 2log 2. Finally E >= log(1/P(L <= N/2-h_0)) >= 8h_0^2/m^3 by (McD). So
P(B) <= 2P(B') <= 8 P(L<=k) exp(-4 rho h_0^2/m^3). QED

## 5. Sums of independent variables

Call an integer variable X with range contained in an interval of length b **delta-nice (at scale b)** if there are an interval J of q >= max(2, delta b) consecutive
integers and H in J with |H| >= 0.9q and P(X=h) >= delta/b for h in H.

**Lemma 5.** For a delta-nice X, Var X >= c(delta) b^2 and |E e^{itX}| <= exp(-c(delta) min(1,b^2t^2)) for |t| <= pi. If q >= cb with a constant c, then
Var X >= c' delta^2 b^2.

*Proof.* 1-|E e^{itX}|^2 >= (delta/b)^2 sum_{h,h' in H}(1-cos t(h-h')). If |t|q <= pi, use 1-cos u >= 2u^2/pi^2 and
sum_{H x H}(h-h')^2 >= |H|^2(|H|^2-1)/6. If |t|q >= pi, then |sum_{h in J}e^{ith}| <= 1/sin(pi/2q) <= 0.71q, so |sum_{h in H}e^{ith}| <= 0.81q, while |H| >= 0.9q.
The variance bound is the same sum. QED

If the law is tilted by e^{-sX} with 0 <= s <= tau/b, probabilities change by factors in [e^{-tau},e^{tau}], so X stays delta e^{-tau}-nice.

**Lemma 6.** Let X_1,...,X_{n'}, n' <= n, be independent integer variables, each with range contained in an interval of length b, at least eta n of them delta-nice,
b <= n. Let Z be their sum plus a constant, let the law of Z tilted by e^{-sZ}, 0 <= s <= tau/b, have mean exactly the integer k. Then for n >= n_0(delta,eta,tau),
P(Z=k+1)/P(Z=k) >= e^s (1 - A_0/(sqrt(n) b)), A_0 = A_0(delta,eta,tau).

*Proof.* Let p_s be the tilted law, phi its characteristic function, V its variance: c n b^2 <= V <= n b^2. By Lemma 5
|p_s(k+1)-p_s(k)| <= (1/2pi) int |t| exp(-c n min(1,b^2t^2)) dt <= C/(n b^2). With third moments sum beta_3 <= n b^3 the standard comparison
|phi(t)e^{-ikt} - e^{-Vt^2/2}| <= 16 (sum beta_3)|t|^3 e^{-Vt^2/3} for |t| <= V/(4 sum beta_3) (note V/(4 sum beta_3) >= c/b) and Lemma 5 for larger t give
p_s(k) = (2 pi V)^{-1/2}(1+O(n^{-1/2})) >= c/(sqrt(n) b). Finally P(Z=k+1)/P(Z=k) = e^s p_s(k+1)/p_s(k). QED

The same comparison gives P(Z <= EZ) >= 1/4 for n >= n_0 (Berry-Esseen).

**Lemma 7 (free letters).** Let S be a word in {O,E}^b (b large) with o letters O and e letters E, o,e >= b/8. Then for one of the two letter types ("free"), at least b/32
letters x of that type satisfy |#(other letters after x) - #(other letters before x)| >= b/32.

*Proof.* If at least o/4 letters O have imbalance >= e/4, take O. Otherwise more than 3o/4 of the O's are "central" (imbalance < e/4) and have more than
3e/8 letters E before them. So each of the first floor(3e/8) letters E has at least 3o/4 letters O after it and at most o/4 before it, imbalance >= o/2. QED

## 6. Range A: k <= C_2 m

Let C_2 be any constant and B a large even constant depending on C_2. Let R = floor(m/B) and split the values 1..RB into R blocks of B consecutive values.
Call w ~ w' if they differ by permuting values inside the blocks. On a class, L = c + sum_j L_{S_j}(sigma_j), where S_j in {O,E}^B is the parity word of the positions
occupied by block j, sigma_j in S_B is arbitrary and L_S(sigma) counts inversions of sigma between letters of different type. So the generating function of a class is
q^c prod_j T_{S_j}(q), T_S = sum_sigma q^{L_S(sigma)}. We show that for m large **every class that meets {L=k} contains at least as many elements with L=k+1 as with L=k.**

*Balance.* If L(w) <= k <= C_2 m, then sum|w(p)-p| <= 10C_2 m. At most B/8 values of a block come from outside positions with displacement <= B/16, and at most
160C_2 m/B positions have larger displacement. So for B large at least 3R/4 blocks have between B/4 and 3B/4 letters O ("balanced"). This depends only on the class.
As sigma -> reversed sigma shows, E L_S = oe/2, so the mean of L on the class is at least c + 0.07RB^2 >= 2(C_2 m + 1) + c for B large. Put k' = k-c; so 0 <= k' <= (mean of inner part)/2.

*(a) k' <= R/4.* In a class element let u (resp. d) be the number of v with v, v+1 in the same block, at positions of opposite parity, in order (resp. inverted). Exchanging v and v+1
changes L by +1 (resp. -1) and nothing else. Hence sum_{L=k} u = sum_{L=k+1} d over the class. If L = k, at least 3R/4-k' >= R/2 balanced blocks have L_{S_j}(sigma_j) = 0;
each contains both types, hence consecutive values of different type, which are not inverted: u >= R/2. If L = k+1, then d <= k'+1 <= R/4+1. So the claim holds for R > 4.

*(b) R/4 < k' <= half the mean.* The L_{S_j} are independent with laws from a finite list. Tilt by e^{-s.} so that the mean is k'. The mean must drop by a fixed positive fraction of itself
(at least c(B)R) and its derivative is at most R B^4, so s >= s_min(B) > 0. The mean at tilt s is at most R C(B)e^{-s}, so s <= s_max(B). For a balanced S, L_S takes the values 0 and 1
with probability at least 1/B! each (sort; then exchange two consecutive values of different type). So Lemma 6 applies with n = R, scale b = B^2/4, J = {0,1}, and the ratio is at least
e^{s_min}(1 - O_B(R^{-1/2})) > 1 for m large.

Summing over classes, a_k <= a_{k+1} for all 0 <= k <= C_2 m, m >= m_A(C_2).

## 7. Range B: C_2 m <= k <= N/2 - m^{1.55}

By Section 6 and induction on k assume a_0 <= a_1 <= ... <= a_k. Then

**(7.1)** P(L=k) >= P(L<=k)/(k+1) >= m^{-2}P(L<=k).

Put s̄ = 1/D if k <= delta_0 m^2 and s̄ = h_0/m^3 otherwise. Since D <= m/8 and h_0 <= m^2/8, s̄ <= 1/D always, and Q := s̄^2 m D^2 >= c m^{0.1}.
Lemmas 3 and 4 give, for every fixed small rho and m >= m(rho):

**(7.2)** with h = rho s̄ m D^2:  P(L <= k-h) <= 8 P(L<=k) exp(-c s̄ h) = 8P(L<=k)exp(-c rho Q).

(First case h = rho k. Second case h = rho(D/m)^2 h_0 with delta_0 <= D/m <= 1/8.)

**Fibres.** Fix a small universal eps, then C_2 = C_2(eps) large. Let b = ceil(eps D), so b <= 2 eps D and b is large; R = floor(m/b). Split the values 1..Rb into R blocks of b
consecutive values. Realize w by first drawing which block sits at which position, then i.i.d. uniform reals inside each block. If a block's parity word S_j has at least b/8
letters of each type it is *balanced*; Lemma 7 (applied to S_j, with a fixed rule) names its free type. Let G record all block positions, all values outside the balanced blocks and all values of the
non-free type in balanced blocks. Given G, L = const + sum over free positions p of f_p(x_p) with independent x_p uniform in unit intervals, and f_p has range at most b: as x_p crosses a frozen value y_q of
its block, f_p changes by +1 or -1 according to the side of q (and only if q has the other parity, which holds). If p is one of the b/32 letters of Lemma 7, f_p(1)-f_p(0) has absolute value
>= b/32, so f_p takes every value of an interval J with q >= b/32 elements. If at most b/400 of the gaps between frozen values of the block are shorter than delta/b, then f_p(x_p) is delta-nice.
Call a balanced block with this property *good*.

Constants: K_0 = 3*10^4, Q_0 = ceil(K_0/eps), eta = 1/(64Q_0) (so eta >= c eps), and delta = eps^{C} for a suitable C, chosen in (ii). Call G **nice** if it has at least eta R good blocks. Then the sum has at least eta m/64
nice terms, V_G := Var(L|G) satisfies v_0 m b^2 <= V_G <= m b^2 with v_0 = c eta delta^2 >= eps^{C}. Under tilts by e^{-rL}, 0 <= r <= 1/b, the variance stays in [e^{-2}V_G, e^2V_G]. Let M_G = E[L|G].

If G is a value of the data with P(L<=k|G) > 0, then all members of the fibre of G, and even all words obtained by permuting values inside the blocks, have L <= k + R b^2/4 <= (1+eps)k.

**(i) Few balanced blocks.** *P(L<=k, fewer than 2 eta R balanced blocks) <= P(L<=k)e^{-c(eps)m}.*
Group the blocks into macro-blocks of Q_0 consecutive blocks (one macro-block with all blocks if Q_0 > R); let Lambda be the number of values in one, and let their number be R_M >= max(1, R/(2Q_0)).
If Q_0 <= R, then Lambda >= K_0 D, and by (1.1), as in Section 6, all but at most 1/4 of the macro-blocks have at most Lambda/8 + Lambda/16 values at positions outside the macro-interval, hence a fraction of O's in
[1/4,3/4]. If Q_0 > R, this holds trivially, because there are m/2+O(1) positions of each parity and Lambda >= m-b. So if fewer than 2 eta R blocks are balanced, at least R/(4Q_0) macro-blocks (at least one) have
O-fraction in [1/4,3/4] and contain no balanced block. Each contains two adjacent blocks, one with more than 7b/8 letters O and one with fewer than b/8.
Choose such an oriented pair in exactly ceil(R/(4Q_0)) macro-blocks; there are at most e^{2R} possible collections Q. For fixed Q, permute the values inside each of the double blocks uniformly. The
probability of the described separation is at most e^{-c b} for each (hypergeometric tail), independently, and L changes by at most |Q| b^2 <= C eps^2 k in a class. So with Lemma 2 the probability is at most
P(L<=k) exp(2R - c b|Q| + C eps^2 log(1/eps) m), where b|Q| >= c eps m and R <= m/(eps C_2). For eps small and then C_2 large this is <= P(L<=k)e^{-c eps m}.

**(ii) Many balanced, few good.** *P(L<=k, >= 2 eta R balanced blocks, G not nice) <= P(L<=k)e^{-eps m}.* Given the block positions, the e_j <= b frozen values of a block are i.i.d. uniform; any j given gaps have joint density
at most b^j, so more than b/400 gaps are shorter than delta/b with probability at most 2^{b+1}delta^{b/400} <= e^{-K b} for delta = e^{-400(K+2)}. More than eta R such blocks: probability <= 2^R e^{-K eta m/2}. With
Lemma 2 (rho = eps) the total is <= P(L<=k)exp(C eps log(1/eps)m + R - K eta m/2). Since eta >= c eps, K = C log(1/eps) suffices, i.e. delta = eps^{C}.

**(iii) k too far below M_G.** Let t = C_4 eps log(1/eps) <= 1. For nice G let the *own tilt* be the s with mean of L under e^{-sL}P(.|G) equal to k (s = infinity if there is none and k is at or below the minimum).
*P(L<=k, G nice, own tilt > t/b) <= P(L<=k)e^{-c(eps)m}.*
Here M_G - k >= int_0^{t/b} (tilted variance) >= e^{-2}tV_G/b. We may assume P(L<=k|G)>0, so M_G-k <= eps k/2. Sort these G dyadically: M_G-k in [h,2h).
Since M_G <= k+2h, P(L<=k+2h|G) >= 1/4, so Lemma 2 bounds the probability of the group by 4P(L<=k)exp(C(2h/k)log(k/2h)m). Here hm/k = h/D <= 2 eps h/b, and h >= e^{-2}t v_0 m b/2 gives log(k/2h) <= C log(1/eps). On the
other hand, with r = e^{-5}t/b, P(L<=k|G) <= exp(-r h + r^2e^2V_G/2) <= exp(-r h/2) = exp(-e^{-5}t h/(2b)). For C_4 large the product is at most 4P(L<=k)exp(-c t h/b), and h/b >= c(eps) m. Sum over at most C log m
dyadic h.

**(iv) k too close to or above M_G.** Let h_1 = A sqrt(m) b with a constant A = A(eps). *P(G nice, M_G <= k+h_1) <= P(L<=k)exp(-c(eps)m^{0.1}).*
Let h be as in (7.2) with rho = rho(eps) small. Since b <= 2 eps D, h/(sqrt(m) b) >= (rho/2eps)sqrt(Q) -> infinity, so h_1 <= h for m large. For such G tilt P(.|G) with r = 4e^2(h+h_1)/V_G; then r b <= 8e^2 rho s̄D^2/(v_0 b) <= 8e^2 rho/(v_0 eps) <= 1.
The mean is at most M_G-4(h+h_1), and by Chebyshev L <= M_G-h_1-h <= k-h with probability >= 1/2 for m large. The entropy of the tilt is at most r^2e^2V_G/2 <= C h^2/(v_0 m b^2), so by (DP)
P(L<=k-h|G) >= (1/4)exp(-C rho^2 Q/(v_0 eps^2)). With (7.2), P(such G) <= 32 P(L<=k)exp(-c rho Q + C rho^2 Q/(v_0 eps^2)); take rho a small multiple of v_0 eps^2.

**Conclusion.** Let G be nice, M_G >= k+h_1, own tilt s <= t/b <= 1/b. By Lemma 6 (n = m, tau = 1), with A_0 = A_0(eps), P(L=k+1|G) >= e^s(1-A_0/(sqrt(m) b))P(L=k|G). Since h_1 <= M_G-k <= e^2 s V_G <= e^2 s m b^2,
s >= A/(e^2 sqrt(m) b); fixing A = 4e^2A_0 gives A_0/(sqrt(m)b) <= s/4 and, as s <= 1, P(L=k+1|G) - P(L=k|G) >= (s/2)P(L=k|G) >= c m^{-3/2}P(L=k|G).
By (i)-(iv) all other G together satisfy P(other G, L=k) <= P(L<=k)exp(-m^{0.09}) <= m^2 exp(-m^{0.09})P(L=k), using (7.1). Hence
P(L=k+1)-P(L=k) >= c m^{-3/2}P(L=k)/2 - m^2 exp(-m^{0.09})P(L=k) > 0 for m large (independently of k). This is the induction step.

Order of choice of constants: eps (universal, small), then eta, delta, v_0, t, then C_2, A_0, A, rho, then m large.

## 8. Range C: N/2 - m^{1.55} - 1 <= k <= (N-1)/2

Let Y = L-N/2 (symmetric about 0), psi(z) = E e^{zY}, x = k+1/2-N/2. Then -m^{1.55}-1 <= x <= 0; if x = 0 then a_k = a_{k+1}; so let x <= -1/2.
Write 1(u>v)-1/2 = (u-1/2)-(v-1/2)+r(u,v). Then |r| <= 1/2, r(v,u) = -r(u,v), int r(u,v)du = 0 = int r(u,v)dv, and Y = l + R with l = sum_p c_p(U_p-1/2),
R = sum_{p<q, q-p odd} r(U_p,U_q), |c_p| <= m/2. Let sigma^2 = Var l = sum c_p^2/12; m^3/200 <= sigma^2 <= m^3/100 for m large.

**Claim 1.** For 0 <= s <= 300m^{-1.45} and |t| <= T := log m/sigma, z = -s+it: |psi(z) - e^{sigma^2z^2/2}| <= omega e^{sigma^2s^2/2}, omega = m^{-0.2}, for m large.

*Proof.* |z c_p| <= C m^{-0.45}, so E e^{zl} = prod_p sinh(zc_p/2)/(zc_p/2) = e^{sigma^2z^2/2}(1+O(m^{-0.8})). Let Q_s be the product measure with density proportional to e^{-sl}; its coordinate densities are 1+kappa_p,
|kappa_p| <= C m^{-0.45}. Then |psi(z)-E e^{zl}| <= E e^{-sl} * E_{Q_s}|e^{zR}-1|. Condition on y = (values at even positions): R = sum_{p odd} rho_p(x_p), rho_p(x) = sum_q ± r(x,y_q). By Hoeffding at m
grid points, monotonicity, and a union over the at most 2m index sets {q>p}, {q<p}, outside an event of Q_s-probability e^{-cm^{0.2}} all sup|rho_p| <= m^{0.6} (the bias from kappa is O(m^{0.55})).
On the good event |E_{Q_s}rho_p(x_p)| = |int rho_p kappa_p| <= C m^{0.15}, so given y the variable R has mean O(m^{1.15}) and is sub-Gaussian with variance proxy C m^{2.2}. As |z| <= C m^{-1.45},
E_{Q_s}[|e^{zR}-1| | y] = O(m^{-0.3}). On the bad event use Cauchy-Schwarz and E_{Q_s}e^{2s|R|} <= e^{Cm^{0.1}}, which follows from (McD) (one coordinate changes R by at most m) and |E_{Q_s}R| <= C m^{1.1}. QED

**Claim 2.** For the same s and T <= |t| <= pi: |psi(-s+it)| <= e^{sigma^2s^2/2} exp(-c log^2 m), m large.

*Proof.* Condition on y. For odd p, L is a sum of independent f_p(x_p) with range <= m, and |f_p(1)-f_p(0)| >= m/9 for at least m/5 of the odd p (those with |m-2p| >= m/4). If at most m/100 gaps of y are shorter than delta/m,
these are delta-nice at scale m, also after tilting by e^{-s f_p} since s m -> 0. By Lemma 5 |E[e^{zY}|y]| <= E[e^{-sY}|y]exp(-c m min(1,m^2t^2)), and m*m^2T^2 >= c log^2 m. For delta = 2^{-200} the exceptional y have probability at most
2^{-m} (as in 7(ii)); their contribution is at most (E e^{-2sY})^{1/2}2^{-m/2} <= e^{Cm^{0.1}}2^{-m/2}. By Claim 1, psi(-s) <= 2e^{sigma^2s^2/2}. QED

**Conclusion.** For every s >= 0, by periodicity in the imaginary direction,
Delta := P(L=k+1)-P(L=k) = (1/2 pi i) int_{Re z=-s, |Im z|<=pi} psi(z)e^{-xz}(-2 sinh(z/2))dz. Let g be the density of N(0,sigma^2). The same integral over the full line with
psi replaced by e^{sigma^2z^2/2} is g(x+1/2)-g(x-1/2), and since g(x+1/2)/g(x-1/2) = e^{|x|/sigma^2},
  g(x+1/2)-g(x-1/2) >= c (|x|/sigma^3) e^{-x^2/2sigma^2}.   (8.1)

*Case |x| >= omega^{1/3}sigma.* Take s = |x|/sigma^2 (<= 300m^{-1.45}). On the line |e^{-xz}| = e^{-|x|s} and |sinh(z/2)| <= s+|t|. By the claims the error is at most
C e^{-x^2/2sigma^2}[omega(sT+T^2) + e^{-c log^2 m}] <= C e^{-x^2/2sigma^2} omega log^2 m (|x|/sigma^3+1/sigma^2), which is o(1) times (8.1), since 1/sigma^2 <= omega^{-1/3}|x|/sigma^3.

*Case 1/2 <= |x| < omega^{1/3}sigma.* Take s = 0. As psi(it) is real and even, Delta = -(1/pi)int_{-pi}^{pi}psi(it)sin(t/2)sin(xt)dt, and likewise for the Gaussian. With |sin(xt)sin(t/2)| <= |x|t^2 the error is at most
C|x|[omega T^3 + e^{-c log^2 m}] = o(|x|/sigma^3), again o(1) times (8.1).

So Delta > 0 for m large, uniformly in k. Together with Sections 6 and 7 this proves (*) for all m >= m_0. **QED**

## 9. Computation

`poly.cpp` computes all P_m, m <= M, exactly. It inserts the values in increasing order; the state is the parity word of the unfilled positions up to complement. `unimodal_check.py` recombines
two residues, checks sum = m!, symmetry, the degree and (m <= 8) direct enumeration, and tests unimodality.

Result: for 1 <= m <= 30 (that is, n <= 29) the only non-unimodal P_m are m = 4 and m = 12 (n = 3, 11), in agreement with the paper for n <= 17.
Run: `g++ -O2 -fopenmp poly.cpp -o poly && ./poly 30 | python3 unimodal_check.py`.

The case n = 19 (m = 20), which the paper calls out of reach, is unimodal.
`lemma_checks.py` tests (1.1), the deletion step of Lemma 2, the insertion bound of Lemma 3, the exact mean in Lemma 4, Lemma 7 and the bounds on c_p.

## 10. What remains uncertain

* m_0 is not explicit. Between the computed range and m_0 nothing is proved, so the exact list of failures is still open.
* The proof uses many "for m large" steps and has not been read by a second person or checked in Lean.
* The type A conjecture for k >= 3 (Conjecture 1.2 of the paper) is not treated here.

## References

* N. Chapelier-Laget, J. Fromentin, arXiv:2412.19593v1 (read).
* F. Brenti, A. Carnevale, *Odd length: odd diagrams and descent classes*, arXiv:1707.00987 (seen only as search extracts).
* Standard facts used: the Diaconis-Graham inequality, McDiarmid's and Hoeffding's inequalities, Han's inequality for relative entropy, the Berry-Esseen/Esseen comparison of characteristic functions (Petrov, *Sums of Independent Random Variables*, Ch. V). Quoted from memory, not re-read.
* The issue the-omega-institute/trureturing 29508 names this paper; its title concerns Conjecture 4.1 and its text could not be opened.
* Prior art: the lookup script and several web searches found no treatment of large n. GitHub searches were partly rate-limited; Zenodo, the Palomar registry and Semantic Scholar could not be reached.
