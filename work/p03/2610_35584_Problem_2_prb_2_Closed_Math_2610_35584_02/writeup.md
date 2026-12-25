# Continuity of the phase-corrected gradient on W^{s,p}: exactly p < infinity and s < 1 + 1/p

**Source.** L. E. Hientzsch, R. Scandone, R. Wegner, *Boundedness and continuity of phase-corrected gradients on Sobolev spaces*, arXiv:2610.35584v1, Problem 2. The paper settles p = 2 (Theorem 1.1: continuous iff s < 3/2) and says that its method is not naturally applicable to p != 2.

## Statement

For psi in W^{1,1}_loc(R^d;C) with weak gradient G = grad psi (a function with values in the real-linear maps R^d -> C) let P = psi/|psi| on {psi != 0}, P = 0 on {psi = 0}, and F = conj(P) G. This is the paper's phase-corrected gradient (G = 0 a.e. on {psi = 0}, reproved in Step 3).

W^{s,p} is the Sobolev space for integer s and the Sobolev-Slobodeckij space for non-integer s = m + t, 0 < t < 1: derivatives of order <= m in L^p and, for those of order m, finite seminorm [f]_{t,p}^p = int int |f(x+h)-f(x)|^p |h|^{-d-tp} dx dh (Hoelder seminorm if p = infinity). The paper writes the seminorm only for p = 2; this reading for p != 2 is ours. Nothing is claimed for Bessel potential spaces.

**Theorem.** Let d >= 1, s >= 1, 1 <= p <= infinity. The map psi -> F is well defined and continuous from W^{s,p}(R^d;C) to W^{s-1,p}(R^d;C^d) if and only if p < infinity and s < 1 + 1/p.

Consequence: since grad|psi| = Re F and | |psi_n| - |psi| | <= |psi_n - psi|, the map psi -> |psi| is continuous on W^{s,p} for p < infinity, 1 <= s < 1 + 1/p.

## Necessity

Let chi in C_c^infinity(R^d) with chi = 1 near 0, and psi(x) = x_1 chi(x), which lies in every W^{s,p}. Near 0, F = sign(x_1) e_1 a.e.

* p = infinity, any s >= 1. psi_n = psi + chi/n converges to psi in W^{s,infinity}. Near 0, F_n = sign(x_1 + 1/n) e_1, so |F_n - F| = 2 on the part of the strip -1/n < x_1 < 0 near 0, which has positive measure. Hence the L^infinity norm of F_n - F is >= 2.
* p < infinity, s >= 1 + 1/p, t = s-1 < 1. Then tp >= 1. For x near 0 with x_1 > 0 the ball of centre x - 2x_1 e_1 and radius x_1 lies in {y_1 < 0}, and |x-y| < 3x_1 there, so the inner integral of the seminorm is >= c x_1^{-tp}, which is not integrable near x_1 = 0. So F is not in W^{t,p}.
* p < infinity, s - 1 >= 1. If F were in W^{s-1,p}, sign(x_1) would have a weak x_1-derivative g in L^1 near 0. Take a test function Phi supported near 0 with c = int sign(x_1) d_1 Phi != 0 and Phi_e(x) = Phi(x_1/e, x_2, ..., x_d). Then int sign(x_1) d_1 Phi_e = c for all e, while int g Phi_e -> 0 by dominated convergence. Contradiction. (The case p = 1, s = 2 is here.)

## Sufficiency: notation

Let p < infinity, G in L^p, B_r = {|h| < r}, |.| the operator norm on G. C denotes constants depending only on d, t, p. For an integer k and u >= 0 put

* osc_k(f) = int_{B_{2^-k}} int |f(x+h)-f(x)|^p dx dh,
* R_h(x) = psi(x+h) - psi(x) - G(x)h, and Rem_k = int_{B_{2^-k}} int (2^k |R_h(x)|)^p dx dh,
* E(u) = {x : |psi(x)| <= u |G(x)|, G(x) != 0}, U(u) = int_{E(u)} |G|^p <= ||G||_p^p.

**(0) Remainder formula.** For every h, for a.e. x: psi(x+h) - psi(x) = int_0^1 G(x+sh)h ds. Indeed, tested against phi in C_c^infinity the left side gives int psi(x)(phi(x-h)-phi(x)) dx = - int_0^1 int psi(x) Dphi(x-sh)h dx ds = int_0^1 int G(x)h phi(x-sh) dx ds = int phi(x) int_0^1 G(x+sh)h ds dx (Fubini on compact sets). Hence by Jensen
 Rem_k <= int_0^1 int_{B_{2^-k}} int |G(x+sh)-G(x)|^p dx dh ds.

**(1) Slab lemma.** Let l: R^d -> C be real-linear, l != 0, c in C, tau > 0, and M a positive integer with 5 M tau <= L. Then S = {h in B_L : |c + l(h)| <= tau |l|} has measure at most 2^d |B_L| / M.
Proof. Choose a unit vector u with |l(u)| > |l|/2. If h and h+s u are both in S then |s||l|/2 <= 2 tau|l|, so |s| <= 4 tau. So the translates S + 5 tau j u, j = 1..M, are disjoint; they lie in B_{2L}. QED

## Step 1. The recursion

Let q >= 3, M >= 1 with 15 M <= 2^{q-1}. For every integer k, with j = k-q+1,

 U(2^{-k}) <= C_q 2^{jd} (osc_j(G) + Rem_j) + (2^{p+d}/M) U(2^{-(k-q)}).   (A)

Proof. Put u = 2^{-k}, L = 2^{-j} = 2^{q-1}u. By translation invariance |B_L| U(u) = int_{B_L} int 1_{E(u)}(x+h)|G(x+h)|^p dx dh. Take x, h with x+h in E(u).
 (a) If |G(x+h)-G(x)| >= |G(x+h)|/2, then |G(x+h)|^p <= 2^p|G(x+h)-G(x)|^p.
 (b) Otherwise |G(x+h)| <= 2|G(x)|, G(x) != 0 and |psi(x) + G(x)h + R_h(x)| = |psi(x+h)| <= 2u|G(x)|. If |R_h(x)| >= u|G(x)| then |G(x+h)|^p <= 2^p(|R_h(x)|/u)^p = 2^p 2^{(q-1)p}(2^j|R_h(x)|)^p.
 (c) Otherwise |psi(x)+G(x)h| <= 3u|G(x)|. Then |psi(x)| <= (3+2^{q-1})u|G(x)| <= 2^q u|G(x)|, so x in E(2^q u), and by (1) with tau = 3u the measure of such h in B_L is at most 2^d|B_L|/M, while |G(x+h)|^p <= 2^p|G(x)|^p.
Integrate the three cases and divide by |B_L| = c 2^{-jd}. QED

## Step 2. Summation

Let 0 < t, a := tp < 1 and [G]_{t,p} < infinity. For integers K >= 0 put

 O_K = int_{B_{2^-K}} int |G(x+h)-G(x)|^p |h|^{-d-a} dx dh,  T_K = sum_{k>=K} 2^{ka} U(2^{-k}).

(2) sum_{k>=K} 2^{k(d+a)} (osc_k(G) + Rem_k) <= C O_K. For osc, sum_{k>=K, 2^k < 1/|h|} 2^{k(d+a)} <= C 1_{|h|<2^-K}|h|^{-d-a}. For Rem use the bound in (0) in the same way and substitute h' = sh: the factor is s^{-d}s^{d+a} = s^a <= 1, and |h'| < 2^{-K}.

Multiply (A) by 2^{ka} and sum. The last term carries 2^{qa}2^{p+d}/M, and M can be taken of size about 2^q/30. As a < 1, we can fix q = q(d,t,p) with this factor <= 1/2. Then

 T_{K+q} <= C O_K + T_K/2,   T_0 <= C(||G||_p^p + O_0).   (B)

The first is direct (j = k-q+1 >= K+1). For the second, first sum only over k < m: the terms k < q are at most C||G||_p^p, and the partial sum S_m satisfies S_m <= C||G||_p^p + C O_0 + S_m/2 with S_m finite; let m -> infinity.

## Step 3. G = 0 a.e. on {psi = 0}, and the case s = 1

Let only G in L^p. In (A) choose q with 2^{p+d}/M <= 1/2. Translations are continuous in L^p, so 2^{jd}(osc_j(G)+Rem_j) -> 0 as j -> infinity (use the bound in (0)). So the finite limit l of the decreasing sequence U(2^{-k}) satisfies l <= l/2, so l = 0. As U(2^{-k}) >= int_{psi=0}|G|^p, G = 0 a.e. on {psi = 0}.

Let psi_n -> psi in W^{1,p}. Then F_n - F = conj(P_n)(G_n - G) + conj(P_n - P)G. The first term tends to 0 in L^p. Along a subsequence psi_n -> psi a.e., so P_n -> P a.e. on {psi != 0}, and G = 0 a.e. elsewhere; dominated convergence (majorant 2^p|G|^p) gives F_n -> F in L^p along the subsequence. Every subsequence has such a further subsequence, so F_n -> F in L^p. This settles s = 1.

## Step 4. Fine scales of F

For integers kappa >= K >= 0,

 J_kappa(F) := int_{B_{2^-kappa}} int |F(x+h)-F(x)|^p|h|^{-d-a} dx dh <= C ( O_kappa(G) + T_K + 2^{Kp - kappa(p-a)} ||G||_p^p ).   (C)

Proof. J_kappa(F) <= 2^{d+a} sum_{k>=kappa} 2^{k(d+a)} osc_k(F). Let |h| < u = 2^{-k} and D = P(x+h)-P(x). Then |F(x+h)-F(x)| <= |G(x+h)-G(x)| + |G(x)||D|. Always |D| <= 2, and |D| <= 2|psi(x+h)-psi(x)|/|psi(x)| if psi(x) != 0. Let G(x) != 0 and r = |psi(x)|/|G(x)|. If r <= u, |G(x)||D| <= 2|G(x)|. If r > u, |G(x)||D| <= 2(|G(x)|u + |R_h(x)|)/r <= 2|G(x)|u/r + 2|R_h(x)|/u. With w(v) = min(1,v)^p (w = 1 if r = 0),

 osc_k(F) <= C ( osc_k(G) + Rem_k + 2^{-kd} int |G|^p w(2^{-k}/r) dx ).

The first two terms are summed by (2). For the third, for each r >= 0,
 sum_{k>=kappa} 2^{ka} w(2^{-k}/r) <= C ( sum_{k>=K, 2^{-k}>=r} 2^{ka} + 2^{Kp-kappa(p-a)} ).
If r > 2^{-K}, the left side is at most sum_{k>=kappa} 2^{ka-kp+Kp}, a geometric series as a < 1 <= p. If 0 < r <= 2^{-K}, let m >= K be maximal with r <= 2^{-m}: the terms k <= m are in the sum on the right, and those with k > m are at most 2^{ka}2^{-(k-m-1)p}, with sum C 2^{ma}. If r = 0 the right side is infinite. Integrate against |G|^p. QED

(With kappa = K = 0, (B) and the trivial bound for |h| >= 1 this also gives [F]_{t,p}^p <= C(||G||_p^p + [G]_{t,p}^p), so F is in W^{t,p}; scaling removes ||G||_p. This is the positive part of Problem 1.)

## Step 5. Continuity for 1 < s < 1 + 1/p

Here s = 1+t with 0 < t < 1 and a = tp < 1. Let psi_n -> psi in W^{s,p} and D_n = ||G_n-G||_p^p + [G_n-G]_{t,p}^p -> 0. Then O_K(G_n) <= C(D_n + O_K(G)), ||G_n||_p^p <= C(D_n + ||G||_p^p). By (B) and induction on j

 T_{jq}(psi_n) <= C D_n + b_j,  b_0 = C(||G||_p^p + O_0(G)),  b_{j+1} = C O_{jq}(G) + b_j/2.

As O_K(G) -> 0 for K -> infinity, b_j -> 0. Given eps > 0, choose j with b_j small, K = jq, then kappa >= K with C 2^{Kp-kappa(p-a)}(1+||G||_p^p) and O_kappa(G) small. By (C), limsup_n J_kappa(F_n) <= eps, and the same bound holds for F (constant sequence). For |h| >= delta = 2^{-kappa},

 int_{|h|>=delta} int |(F_n-F)(x+h)-(F_n-F)(x)|^p|h|^{-d-a} dx dh <= 2^p ||F_n-F||_p^p int_{|h|>=delta}|h|^{-d-a} dh -> 0

by Step 3. So limsup_n [F_n-F]_{t,p}^p <= 2^{p+1} eps for every eps > 0. QED

## Status

Complete proof, written by an AI agent. Statement and proof are formalized in Lean 4 with Mathlib in `solution.lean` and were accepted by our checker (id own_arXiv_2610_35584_Problem_2_5e46918b; axioms propext, Classical.choice, Quot.sound only). The Lean proof follows the argument above (dyadic scales, recursion (A), estimates (B) and (C)). Not refereed by a person.

The reading of W^{s,p} for p != 2 as the Sobolev-Slobodeckij space is ours, not the paper's.

Prior art: web searches and our lookup of public trackers found no result for p != 2. GitHub issues and pull requests that name the paper number: none. Not searched: Zenodo, the Palomar registry, papers citing this one (hosts blocked). The survey of Bourdaud and Sickel, which discusses related open questions, was not opened. The folder for Problem 1 of the same paper holds another agent's note that claims boundedness by a different route (dyadic cubes); it was not checked here and is not used.

## References

* L. E. Hientzsch, R. Scandone, R. Wegner, arXiv:2610.35584.
* G. Bourdaud, Y. Meyer, Fonctions qui operent sur les espaces de Sobolev, J. Funct. Anal. (boundedness of |u|, as cited in the paper; not opened).
* D. Li, arXiv:2106.06798 (boundedness of |u| on H^s, s < 3/2; only the theorem headings were read).
