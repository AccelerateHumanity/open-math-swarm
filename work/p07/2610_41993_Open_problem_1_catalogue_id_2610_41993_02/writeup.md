# Lower decay bounds for weakly coupled time-fractional diffusion systems

**Source.** H. Nguyen, T. Nguyen, I. Witt, *Large-Time Upper Decay Estimates for Weakly Coupled Time-Fractional Diffusion Systems*, arXiv:2610.41993v1, Section 7.2, Open problem 1.

**Verdict: partial.** The problem asks for a lower bound "under natural nondegeneracy conditions", without naming them.
We prove, for every m >= 1 (in particular m >= 3):

* Theorem 1: a matching lower bound on time windows of fixed length for all coefficients allowed by (A), (C), (S), under one nondegeneracy condition that is also necessary (and automatic when alpha\* < 1); the pointwise bound, with exact asymptotic profile, when the coefficients converge as t -> infinity (in particular when they do not depend on t); the pointwise bound for small coupling.
* Theorem 2: the pointwise bound for arbitrary time-dependent coefficients when the system is cooperative and the data are nonnegative.
* Theorem 3: under (A), (C), (S) alone the pointwise bound is **false** for time-dependent coefficients, for both alternatives: there are solutions with u(t_n) = 0 (all components) at times t_n -> infinity. So a pointwise bound needs a hypothesis on the sign, size or long-time behaviour of the c_ij, or on the orders.
* Theorem 4: if (S) is strengthened to rho(M) < 1/2, the pointwise bound holds for all time-dependent coefficients and all orders whenever the nondegeneracy vector b is nonzero (automatic for alpha\* < 1).
* Theorem 5: for each fixed m and rho(M) < 1 the pointwise bound holds for all time-dependent coefficients if all orders are small enough.
* Theorem 6: failure as in Theorem 3 already with a single component of order 1 (also for m = 2), for alpha close to 1.

Theorems 1-3 are from a first pass; a second pass rechecked their proofs line by line and added Theorems 4-6.

No Lean formalization was made.

## 1. Setting

Omega is a bounded smooth domain (connected), H = L^2(Omega), |.| the norm of H, 1 >= alpha_1 >= ... >= alpha_m > 0, alpha_m < 1, and

    d_t^{alpha_i}(u_i - u_i^0) - div(A_i grad u_i) + sum_j c_ij(x,t) u_j = 0,   u_i = 0 on the boundary.   (1)

(A) A_i in C^1, symmetric, A_i xi.xi >= kappa_i |xi|^2, kappa_i > 0. (C) c_ij in L^infty(Omega x R_+), c_ii >= 0.
(S) with lambda_i = kappa_i/C_Omega^2 and g_ij = ||c_ij||_infty, the matrix M = (g_ij/lambda_i) has spectral radius < 1.
Write A_i also for the Dirichlet operator -div(A_i grad .), so A_i >= lambda_i. With

    S_i(t) = E_{alpha_i}(-t^{alpha_i}A_i),   R_i(t) = t^{alpha_i-1}E_{alpha_i,alpha_i}(-t^{alpha_i}A_i)

(both e^{-tA_i} if alpha_i = 1), the solution is the unique continuous u : [0,infinity) -> H^m with

    u_i(t) = S_i(t)u_i^0 - int_0^t R_i(t-s) f_i(s) ds,   f_i = sum_j c_ij u_j                                (2)

(Prop. 3.1 of the source). Let r_i(t) = t^{alpha_i-1}E_{alpha_i,alpha_i}(-lambda_i t^{alpha_i}) >= 0. Then ||R_i(t)|| <= r_i(t), int_0^infty r_i = 1/lambda_i, int_0^infty R_i = A_i^{-1}, and r_i(t) <= C t^{-1-alpha_i} for t bounded away from 0.

u^0 is not identically 0; alpha\* = min{alpha_i : u_i^0 != 0}; mu = alpha\* if alpha\* < 1 and mu = 1+alpha_m if alpha\* = 1; I_m = {i : alpha_i = alpha_m}. If alpha\* = 1 all components with alpha_i < 1 have zero data.

**Two operator limits**, by the spectral theorem. For 0 < alpha < 1, as z -> +infinity, z E_alpha(-z) -> 1/Gamma(1-alpha) and z^2E_{alpha,alpha}(-z) -> alpha/Gamma(1-alpha) (note -1/Gamma(-alpha) = alpha/Gamma(1-alpha)). Since the spectrum of A_i lies in [lambda_i, infinity), in operator norm

    t^{alpha}S_i(t) -> A_i^{-1}/Gamma(1-alpha),   t^{1+alpha}R_i(t) -> (alpha/Gamma(1-alpha)) A_i^{-2},   alpha = alpha_i.   (3)

**Lemma 1 (upper bound with uniform constant).** Under (A), (C), (S), |u_i(t)| <= C(1+t)^{-mu}, with C depending only on the alpha_i, lambda_i, g_ij and |u_i^0|.

This is Theorem 1.5 of the source; we need the uniformity of C, so here is a proof. By (S) and Perron-Frobenius (applied to M plus a small positive matrix) there are p_i > 0 and q < 1 with Mp <= qp. From (2),

    |u_i(t)| <= |S_i(t)u_i^0| + int_0^t r_i(t-s) sum_j g_ij|u_j(s)| ds.                                        (4)

*Boundedness.* N(T) = max_i sup_{[0,T]}|u_i|/p_i satisfies N(T) <= max|u_i^0|/p_i + qN(T), so N(T) <= K, uniform in T.

*Integrability if alpha\* = 1.* The nonzero data have alpha_i = 1, so int_0^infty|S_iu_i^0| <= |u_i^0|/lambda_i. Integrating (4) over [0,T], J(T) = max_i int_0^T|u_i|/p_i satisfies J(T) <= K' + qJ(T), so int_0^infty|u_i| <= K''.

*Decay.* Put N_mu(t) = max_i sup_{s<=t}(1+s)^mu|u_i(s)|/p_i, and fix delta in (0,1) with q' = q(1-delta)^{-mu} < 1. In (4) the part s >= (1-delta)t is at most q'p_iN_mu(t)(1+t)^{-mu}. The homogeneous term is <= C(1+t)^{-mu}. The part s < (1-delta)t is, for t >= 1, at most C t^{-1-alpha_i} sum_j int_0^t|u_j|.
If alpha\* = 1 this is <= C t^{-1-alpha_m}. If alpha\* < 1, int_0^t|u_j| <= C N_mu(t)(1+t)^{1-alpha\*}, so the part is <= C (1+t)^{-alpha_i}(1+t)^{-alpha\*}N_mu(t), and there is a T_1 (depending on allowed quantities only) such that for t >= T_1 it is <= ((1-q')/2) p_i N_mu(t)(1+t)^{-mu}.
For t <= T_1 use boundedness. Hence N_mu(t) <= C + ((1+q')/2)N_mu(t), and N_mu is bounded. QED

## 2. The asymptotic equation

Define b = (b_1,...,b_m) in H^m by

* alpha\* < 1: b_i = u_i^0/Gamma(1-alpha\*) if alpha_i = alpha\*, else b_i = 0;
* alpha\* = 1: b_i = (alpha_m/Gamma(1-alpha_m)) int_0^infty u_i(t) dt if i in I_m, else b_i = 0.

(The integral converges by Lemma 1.) If alpha\* < 1 then b != 0 automatically.

**Proposition 2.** Let v_i(t) = t^mu u_i(t). Then, in H, as t -> infinity,

    v_i(t) = A_i^{-1}b_i - int_0^{t/2} R_i(s) sum_j c_ij(t-s) v_j(t-s) ds + o(1).                              (5)

*Proof.* By Lemma 1, |f_i(s)| <= C(1+s)^{-mu}. Split the integral in (2) at s = t/2.

*Late part.* t^mu int_{t/2}^t R_i(t-s)f_i(s)ds = int_0^{t/2}R_i(s)(t/(t-s))^mu sum_j c_ij(t-s)v_j(t-s)ds. Replacing (t/(t-s))^mu by 1 costs at most C int_0^{t/2}r_i(s)((t/(t-s))^mu - 1)ds -> 0 by dominated convergence.

*Case alpha\* < 1.* The early part is <= C t^{alpha\*}t^{-1-alpha_i}t^{1-alpha\*} = Ct^{-alpha_i} -> 0. By (3), t^{alpha\*}S_i(t)u_i^0 -> A_i^{-1}b_i if alpha_i = alpha\*; it tends to 0 if alpha_i > alpha\*; and u_i^0 = 0 if alpha_i < alpha\*.

*Case alpha\* = 1.* The homogeneous terms decay exponentially or vanish. If alpha_i > alpha_m the early part is <= Ct^{1+alpha_m}t^{-1-alpha_i} -> 0 (exponentially small if alpha_i = 1). If i in I_m then u_i^0 = 0, and by (3) and dominated convergence (t^{1+alpha_m}||R_i(t-s)|| is bounded for s <= t/2, and f_i is integrable)

    -t^{1+alpha_m} int_0^{t/2}R_i(t-s)f_i(s)ds -> -(alpha_m/Gamma(1-alpha_m)) A_i^{-2} int_0^infty f_i.

Integrating (2) over (0,infinity) (Fubini) gives int_0^infty u_i = -A_i^{-1}int_0^infty f_i, so the limit is A_i^{-1}b_i. QED

## 3. Theorem 1

**Theorem 1.** Assume (A), (C), (S), and let U(t) = sum_i |u_i(t)|.

(a) *(Window bound, all coefficients.)* If b != 0 there are c > 0, L > 0, T > 0 with max_{t-L<=s<=t} U(s) >= c t^{-mu} for all t >= T. For alpha\* < 1 the hypothesis always holds.

(b) *(Necessity.)* If b = 0 (possible only for alpha\* = 1), then U(t) = o(t^{-mu}).

(c) *(Convergent coefficients.)* Suppose there are c_ij^inf in L^infty(Omega) with c_ij(.,t) -> c_ij^inf in L^1(Omega) as t -> infinity. Let B = diag(A_i) + (c_ij^inf). Then B is invertible and t^mu u(t) -> B^{-1}b in H^m. Hence U(t) >= c t^{-mu} for t >= T if and only if b != 0, and then t^mu U(t) has a positive finite limit.

(d) *(Autonomous coefficients.)* If c_ij = c_ij(x), then

* alpha\* < 1: t^{alpha\*}u(t) -> Gamma(1-alpha\*)^{-1} B^{-1}(u_i^0 1_{alpha_i = alpha\*})_i != 0, so the lower bound always holds;
* alpha\* = 1: t^{1+alpha_m}u(t) -> (alpha_m/Gamma(1-alpha_m)) B^{-1}E B^{-1}u^0, where E is the projection onto the components in I_m. The lower bound holds if and only if (B^{-1}u^0)_i != 0 for some i in I_m.

(e) *(Small coupling, all coefficients.)* Let a_i = |A_i^{-1}b_i|. If for some k, a_k > (M(I-M)^{-1}a)_k, then U(t) >= c t^{-mu} for t >= T.

*Proof.* Let K bound all |v_j(t)|, t >= 1.

(a) Choose k with b_k != 0, a_k = |A_k^{-1}b_k| > 0, and L with int_L^infty r_k <= a_k/(4(1+K sum_j g_kj)). By (5), for large t,
a_k <= |v_k(t)| + (1/lambda_k) sum_j g_kj max_{[t-L,t]}|v_j| + a_k/4 + a_k/4. So max_{[t-L,t]} max_j|v_j| >= c' > 0, and s^{-mu} >= t^{-mu} for s <= t.

(b), (e) Let d_i = limsup|v_i(t)| < infinity. Since r_i is integrable, limsup_t int_0^{t/2}r_i(s)|v_j(t-s)|ds <= d_j/lambda_i. So (5) gives d <= a + Md, hence d <= (I-M)^{-1}a (iterate; M^n -> 0). If b = 0 then d = 0, which is (b). Also liminf|v_k| >= a_k - (Md)_k >= a_k - (M(I-M)^{-1}a)_k, which is (e).

(c) Clearly |c_ij^inf| <= g_ij a.e. Solving BV = b is the same as V = (A_i^{-1}b_i)_i - GV with (GV)_i = A_i^{-1}sum_j c_ij^inf V_j; componentwise norms satisfy |(G^nV)_i| <= (M^n|V|)_i, so I+G is invertible and V = B^{-1}b exists and is unique. Using int_0^infty R_i = A_i^{-1}, (5) gives for w = v - V

    w_i(t) = - int_0^{t/2}R_i(s) sum_j [ c_ij(t-s)w_j(t-s) + (c_ij(t-s)-c_ij^inf)V_j ] ds + o(1).

As the coefficients are bounded and converge in L^1, |(c_ij(t)-c_ij^inf)V_j| -> 0 (dominated convergence along subsequences). So the numbers limsup|w_i| form a vector d <= Md, and d = 0. Finally V = 0 iff b = 0.

(d) Only the formula for b when alpha\* = 1 is needed. Integrating (2) over (0,infinity), with int S_i(t)u_i^0 dt = A_i^{-1}u_i^0 for alpha_i = 1 and u_i^0 = 0 otherwise, gives A_i int u_i + sum_j c_ij int u_j = u_i^0, i.e. int_0^infty u dt = B^{-1}u^0. QED

*Remarks.* The condition in (d) for alpha\* = 1 can fail for coupled systems: take alpha_1 = alpha_2 = 1, the same operators A_1 = A_2, c_31 = c_32 a nonzero constant and all other c_ij = 0, and u_2^0 = -u_1^0 != 0, u_3^0 = 0. Then u_3 = 0 and u decays exponentially.
The hypothesis a_k > (M(I-M)^{-1}a)_k in (e) makes the perturbative statement of Remark 7.1 of the source quantitative: when b_k != 0 is fixed it holds for all sufficiently small g_ij. (For alpha\* = 1, b itself depends on the coupling.)

## 4. Theorem 2 (cooperative systems, arbitrary time dependence)

**Theorem 2.** Assume (A), (C), c_ij <= 0 a.e. for i != j, and u_i^0 >= 0 for all i. (S) is not needed for the lower bounds below. Then u_i >= 0 and

* if alpha\* < 1: U(t) >= c t^{-alpha\*} for t >= T;
* if alpha\* = 1 and u_i is not identically 0 for some i in I_m: U(t) >= c t^{-(1+alpha_m)} for t >= T.

In the second case u_i is not identically 0 as soon as there is a chain j = i_0, i_1, ..., i_l = i with u_j^0 != 0 such that c_{i_{k+1} i_k} is not a.e. zero on Omega x (t,infinity) for any t. If (S) holds and u_i = 0 for all i in I_m, then U(t) = o(t^{-(1+alpha_m)}) by Theorem 1(b).

*Proof.* Let g_i = g_ii and let S'_i, R'_i be the families of the operator A_i + g_i. From the scalar identities S_i = S'_i + g_i R'_i\*S_i and R_i = R'_i + g_i R'_i\*R_i (Laplace transform), (2) is equivalent to

    u_i(t) = S'_i(t)u_i^0 + int_0^t R'_i(t-s) h_i(s) ds,   h_i = (g_i - c_ii)u_i - sum_{j != i} c_ij u_j.      (6)

By subordination S'_i(t), R'_i(t) are averages, with nonnegative weights, of the semigroup e^{-theta(A_i+g_i)}, theta > 0, so they preserve positivity. All coefficients in h_i are nonnegative, so the Picard iterates of (6) starting from 0 are nonnegative; they converge on every [0,T] to u. Hence u >= 0 and h_i >= 0.

If alpha\* < 1 take k with alpha_k = alpha\*, u_k^0 != 0. Then u_k(t) >= S'_k(t)u_k^0 >= 0, and by (3) for A_k+g_k, t^{alpha\*}|S'_k(t)u_k^0| -> |(A_k+g_k)^{-1}u_k^0|/Gamma(1-alpha\*) > 0.

If alpha\* = 1 and i in I_m with u_i != 0, then u_i^0 = 0, so h_i is not a.e. 0, and int_0^{T_0}h_i ds is nonnegative and nonzero for some T_0. For t > T_0, u_i(t) >= int_0^{T_0}R'_i(t-s)h_i(s)ds >= 0, and t^{1+alpha_m} times this converges to (alpha_m/Gamma(1-alpha_m))(A_i+g_i)^{-2}int_0^{T_0}h_i != 0.

Chain: e^{-theta A_i} maps nonnegative nonzero functions to a.e. positive ones (Omega connected), hence so do S'_i(t), R'_i(t), t > 0. So u_j(t) > 0 a.e. for t > 0. If u_{i_k}(t) > 0 a.e. for t > t_k, then h_{i_{k+1}} >= -c_{i_{k+1}i_k}u_{i_k} is nonzero on a set of positive measure in Omega x (t_k,infinity), so by (6) u_{i_{k+1}}(t) > 0 a.e. for all large t. Induct. QED

## 5. Theorem 3 (the pointwise bound fails for general time-dependent coefficients)

**Theorem 3.** Let m >= 3 and let the orders contain 1 at least twice and some alpha in (0,1).

(i) There are A_i, c_ij, u^0 satisfying (A), (C), (S) with alpha\* = alpha < 1, and times t_n -> infinity, with u_i(t_n) = 0 for all i and n.

(ii) If alpha = alpha_m, the same holds with alpha\* = 1; here b != 0, i.e. int_0^infty u_i != 0 for a component of lowest order.

The c_ij can be taken piecewise constant in t (finitely many pieces on bounded intervals) and independent of x. So no bound U(t) >= c t^{-mu}, t >= T, holds, although by Theorem 1(a) windows of a fixed length always contain times where U(s) >= c t^{-mu}.

**Reduction.** Take A_i = C_Omega^2 I for all i, and phi the first Dirichlet eigenfunction of -Laplace, so A_i phi = phi and lambda_i = 1. All data are multiples of phi, so u_i(t) = (scalar)phi. Use three components: x of order alpha and y, w of order 1; all others have zero data and zero coupling, hence vanish. The coefficients are

    c_xy = -a(t),  c_yw = c_wy = -b(t),  c_yx = c_wx = -e(t),  all others 0,   |a| <= 1, 0 <= b <= 1-eta, |e| <= delta := (1-eps)eta,

with eta, eps in (0,1) chosen below. If y^0 = w^0 then y = w always, and (1) reads

    d^alpha(x-x^0) + x = a y,    y' = -y + b y + e x.                                                         (7)

*(S) holds:* M = [[0,1,0],[delta,0,1-eta],[delta,1-eta,0]] has eigenvalue -(1-eta) on (0,1,-1) and the roots of P(z) = z^2-(1-eta)z-delta on span{(1,0,0),(0,1,1)}. P(1) = eta-delta = eps eta > 0 and P is increasing on [1,infinity), so both (real) roots are < 1; the negative one is smaller in modulus than the positive one. So the spectral radius is < 1.

**Choice of parameters.** Let r(t) = t^{alpha-1}E_{alpha,alpha}(-t^alpha) and E(t) = E_alpha(-t^alpha) = int_t^infty r; E decreases from 1 to 0 and E(t) ~ t^{-alpha}/Gamma(1-alpha). For T >= 1 let

    eta = 16 / int_0^T e^sE(s)ds,   L with E(L) = E(T)/8,   eps = E(T)/8.

As T -> infinity, L = O(T) while eta = O(e^{-T}T^alpha). Fix T so large that eta < 1 and e^{-eta L} >= 3/4.

**Phases.** Phase I: a = 1, b = 1-eta, e = delta. Phase II: a = -1, b = 1-eta, e = 0. Phase III: a = b = 0, e = delta. Phase IV: a = b = e = 0.

*Limit under phase I.* If phase I is used from some time on, Theorem 1(c) gives t^mu(x,y) -> (X,Y) with X = beta + Y, eta Y = delta X, where beta = b_x. So Y = (1-eps)X and beta = eps X. **Suppose beta != 0**; by linearity (replace u by -u, same coefficients) let beta > 0, so X > 0.

*Limit of phases II and III.* Let phase I run until a late time s, followed by phase II on [s,s+L] and phase III on [s+L,s+L+T]. Subtract from (2) the same formula for the solution continued with phase I, multiply by t^mu, and use s^mu/t^mu -> 1 uniformly on [s,s+L+T]. Then Gronwall's inequality (weakly singular, on an interval of fixed length) shows that as s -> infinity, (t^mu/X)(x,y)(s+tau) -> (xi,zeta)(tau) uniformly for tau in [0,L+T], where

    xi(tau) = eps + (1-eps)E(tau) + int_0^tau r(tau-sigma)a zeta(sigma)d sigma,   zeta' = -zeta+b zeta+e xi,   zeta(0) = 1-eps,

with a, b, e the values of phases II, III. (For tau = 0: 1 = eps+(1-eps) int_0^infty r.)

On [0,L], zeta(tau) = (1-eps)e^{-eta tau} >= (3/4)(1-eps). For tau in [0,T], using E(tau+L) <= E(L) = E(T)/8 <= E(tau)/8,

    xi(L+tau) <= eps + (1-eps)[ E(tau+L) - (3/4)(E(tau)-E(tau+L)) ] <= eps + (1-eps)(1/8+3/32-3/4)E(tau)
              = eps - (17/32)(1-eps)E(tau) < E(tau)/8 - E(tau)/4 = -E(tau)/8,

because eps <= E(tau)/8 and eps <= 1/8. So xi <= -E/8 throughout phase III, and there

    e^tau zeta(L+tau) = zeta(L) + delta int_0^tau e^s xi(L+s)ds.

Since delta = (1-eps)eta >= (7/8)eta, at tau = T the right side is at most 1 - (7/8)(eta/8)int_0^Te^sE(s)ds = 1 - 7/4 < 0.

So for s large enough, during phase III the actual x stays negative on all of [s+L,s+L+T], and the actual y, positive at s+L, has a first zero s' in this interval. At s' switch to phase IV. From then on y = w = 0 exactly. Under phase IV forever, Theorem 1(c) (limit coefficients 0) gives t^mu x -> beta', where beta' = b_x for this continued solution. **If beta' > 0**, x is eventually positive; x(s') < 0 and x is continuous, so x(t') = 0 at some t' > s'. At t' all components vanish. Then return to phase I and repeat, with s as large as we like, so the times t' = t_n tend to infinity.

**beta != 0 and beta' > 0.**
(i) Data x^0 = 1, y^0 = w^0 = 0: beta = beta' = 1/Gamma(1-alpha) at every stage.

(ii) Data x^0 = 0, y^0 = w^0 = 1: b_x = (alpha/Gamma(1-alpha)) int_0^infty x dt. Let I_n be this integral for the solution continued with phase I after t_n (t_0 = 0), and I'_n the integral for the solution continued with phase IV after the (n+1)-st phase III. Under phase I from time 0 all a, b, e are >= 0, so x, y >= 0 and y(t) >= e^{-t}, so x > 0 for t > 0 and I_0 > 0.
All the solutions considered have the same data and the same bounds on |c_ij|, so by Lemma 1 |x(t)| <= C(1+t)^{-1-alpha} with one C. The solutions defining I_{n+1} and I'_n agree with that defining I_n up to the start s_{n+1} of the next phase II, so both differ from I_n by at most 2C int_{s_{n+1}}^infty (1+t)^{-1-alpha}dt. Choose s_{n+1} so large that this is <= I_0 2^{-n-3}. Then all I_n, I'_n are >= I_0/2 > 0. The final solution has int x >= I_0/2 as well (dominated convergence), so its b is nonzero. QED

## 6. Numerical check

`switching_test.py` integrates (7) with a spectral representation of r (output: `switching_test.out`). With the parameters above, for alpha = 0.3, 0.5, 0.8 with alpha\* = alpha and for alpha = 0.5, 0.8 with alpha\* = 1:

* phase I limit, alpha\* < 1: t^alpha x = 30.938 at t = 1e10, predicted 30.937 (alpha = 0.5); 56.061, predicted 56.058 (alpha = 0.8); 23.79, predicted 24.21 (alpha = 0.3, slower convergence).
* phase I limit, alpha\* = 1: t^{1+alpha}x = 9.740e6, predicted 9.652e6 (alpha = 0.5); 2.944e7, predicted 2.914e7 (alpha = 0.8).
* the predicted sequence of events (x < 0 when y reaches 0, then x = 0 with y = 0) occurs in each of three successive cycles for alpha = 0.5 and 0.8, and in the one cycle run from s = 1e10 for alpha = 0.3.

One run in the output file says FAILED: alpha = 0.3 with s = 1e6. There the start time is too early (phase I had not reached its limit: y/x = 0.56 instead of 0.97), in line with the requirement "s large enough"; it succeeds from s = 1e10. A first version of the script cut the spectral integral at 1e-13 and gave wrong amplitudes for t > 1e10; the cutoff is now 1e-40.
The numerical runs support the proof; they are not part of it.

## 7. Theorem 4 (rho(M) < 1/2 suffices, all coefficients, all orders)

**Theorem 4.** Assume (A), (C), (S) and rho(M) < 1/2. If b != 0 (automatic for alpha\* < 1), then U(t) >= c t^{-mu} for t >= T, for arbitrary time-dependent coefficients.

*Proof.* Suppose not. Then v(t_n) -> 0 for some t_n -> infinity. Let a_i = |A_i^{-1}b_i| and d_i = limsup_{t->infinity}|v_i(t)|. Formula (5) at t = t_n gives a <= Md (reverse Fatou, as in the proof of (b), (e)). Formula (5) for t -> infinity gives d <= a+Md <= 2Md. Since rho(2M) < 1, iteration gives d = 0, hence a = 0 and b = 0, a contradiction. QED

So for alpha\* < 1 no condition on the data is needed, and the condition on the coefficients is just (S) with 1 replaced by 1/2. We do not know whether 1/2 is optimal; by Theorems 3 and 6 it cannot be replaced by 1.

## 8. Theorem 5 (small orders: full range of (S), all coefficients)

**Theorem 5.** Assume (A), (C), (S), b != 0, all alpha_i <= 1/2, and that for some N > 0

    rho(M) * kappa_N < 1,   kappa_N = 1/N + 2^{N(alpha_1+...+alpha_m)} + alpha_1 ln(2) e^{Nm}.                   (8)

Then U(t) >= c t^{-mu} for t >= T, for arbitrary time-dependent coefficients.
For given m and rho(M) < 1, (8) holds as soon as all alpha_i are small enough (choose N with rho(M)(1+1/N) < 1, then the alpha_i). As alpha_1 < 1 here, alpha\* < 1 and b != 0 is automatic.

The admissible orders given by (8) are extremely small when rho(M) is close to 1; the point is qualitative: the failure in Theorems 3 and 6 is an effect of large orders, and for every fixed rho(M) < 1 it disappears for small ones.

*Proof.* Let P_i(t) = 1-E_{alpha_i}(-lambda_i t^{alpha_i}) = lambda_i int_0^t r_i, which increases from 0 to 1.

*Fact 1: tP_i'(t) <= alpha_i,* so P_i(2t)-P_i(t) <= alpha_i ln 2. Indeed F(z) = E_alpha(-z) is completely monotone on z >= 0 (Pollard), so it is convex and z|F'(z)| <= F(0)-F(z) <= 1; and tP_i'(t) = alpha_i z|F'(z)| with z = lambda_i t^{alpha_i}.

*Fact 2: for alpha_i <= 1/2 and s > tau > 0, ||R_i(s-tau)-R_i(s)|| <= r_i(s-tau)-r_i(s).* Let r(t,l) = t^{alpha-1}E_{alpha,alpha}(-l t^alpha), with Laplace transform 1/(z^alpha+l). It is completely monotone, hence decreasing, in t. Moreover d/dl r(.,l) = -r(.,l)\*r(.,l), whose transform is -(z^alpha+l)^{-2} = -1/(z^{2alpha}+2l z^alpha+l^2). For 2alpha <= 1 the denominator is a complete Bernstein function, so the reciprocal is a Stieltjes function, which tends to 0 at infinity and is finite at 0; so r\*r is completely monotone, hence decreasing in t. Therefore r(s-tau,l)-r(s,l) is nonnegative and nonincreasing in l, and the spectral theorem (spectrum of A_i in [lambda_i,infinity)) gives the claim.

*The inequality for limits.* Suppose the bound fails: v(t_n) -> 0, t_n -> infinity. Put w_j(tau) = limsup_n |v_j(t_n-tau)|, tau > 0, a bounded measurable function. Subtract (5) at t_n-tau from (5) at t_n. The terms A_i^{-1}b_i cancel; substituting s for s+tau in the second integral, and using that tails of the integrals beyond t_n/2-O(tau) tend to 0,

    v_i(t_n-tau) = v_i(t_n) + int_0^tau R_i(s)F_i(t_n-s)ds - int_tau^{t_n/2}(R_i(s-tau)-R_i(s))F_i(t_n-s)ds + o(1),   F_i = sum_j c_ij v_j.

By Fact 2 and the reverse Fatou lemma, w_i <= sum_j g_ij K_i w_j, where

    (K_i w)(tau) = int_0^tau r_i(s)w(s)ds + int_tau^infinity (r_i(s-tau)-r_i(s))w(s)ds.

*A supersolution.* Let Q = P_1+...+P_m and h = e^{NQ}, a nondecreasing function with 1 <= h <= e^{Nm}. Then K_i h <= (kappa_N/lambda_i) h:
the first integral is (1/lambda_i)int_0^tau P_i'e^{NQ} <= (1/lambda_i)int_0^tau Q'e^{NQ} <= h(tau)/(N lambda_i);
on (tau,2tau) the kernel has mass at most int_0^tau r_i <= 1/lambda_i, and h(s) <= h(2tau) <= 2^{N sum alpha_j}h(tau) by Fact 1;
on (2tau,infinity) the kernel has mass int_tau^{2tau}r_i <= alpha_i ln(2)/lambda_i by Fact 1, and h(s) <= e^{Nm}h(tau).

*Conclusion.* Choose p_i > 0 and q >= rho(M) with Mp <= qp and q kappa_N < 1. Let C be the least number with w_j <= C p_j h for all j. Then w_i <= C sum_j g_ij p_j K_i h <= C kappa_N (Mp)_i h <= q kappa_N C p_i h, so C <= q kappa_N C and C = 0. Thus v(t_n-tau) -> 0 for every tau > 0, and (5) at t = t_n with dominated convergence gives A_i^{-1}b_i = 0 for all i, contradicting b != 0. QED

## 9. Theorem 6 (failure with two components, one of order 1)

**Theorem 6.** There is alpha_0 < 1 such that the following holds for every m >= 2 and every list of orders which contains 1 and some alpha in [alpha_0,1). There are A_i, c_ij (independent of x, piecewise constant in t), u^0 satisfying (A), (C), (S) with alpha\* = alpha, and times t_n -> infinity with u(t_n) = 0 in all components. If alpha = alpha_m, the same holds with alpha\* = 1 and b != 0.

Compared with Theorem 3, only one component of order 1 is needed (so m = 2 is covered), at the price of alpha close to 1.

*Proof.* As in Theorem 3 take A_i = C_Omega^2 I, one eigenfunction phi, and only two coupled components: x of order alpha, y of order 1, c_xy = -a(t), c_yx = -e(t), all other c_ij = 0:

    d^alpha(x-x^0)+x = a y,   y' = -y+e x,   |a|, |e| <= g < 1.

Then M has the block [[0,g],[g,0]] and zeros, and rho(M) = g. Phase I: a = e = g. Phase II: a = -g, e = g. Phase III: a = e = 0.

*Window limit.* If phase I is used forever, Theorem 1(c) gives t^mu(x,y) -> X(1,g), with beta = b_x = (1-g^2)X. Assume beta != 0, and then beta > 0 by linearity. If phase I ends at time s and phase II is used on [s,s+3], then exactly as in Theorem 3 (compare with the solution continued with phase I; Gronwall), as s -> infinity (t^mu/X)(x,y)(s+tau) -> (xi,zeta)(tau) uniformly on [0,3], where, with E(tau) = E_alpha(-tau^alpha) and r = -E',

    xi(tau) = (1-g^2)+g^2E(tau)-g int_0^tau r(tau-sigma)zeta(sigma)dsigma,   zeta' = -zeta+g xi,   zeta(0) = g.

*Limit alpha -> 1, g -> 1.* E(tau) -> e^{-tau} uniformly on [0,3], and r(tau) -> e^{-tau} pointwise with 0 <= r <= tau^{alpha-1}/Gamma(alpha) <= C tau^{-1/2} for alpha in [1/2,1), so r -> e^{-tau} in L^1(0,3). By Gronwall (xi,zeta) converges uniformly on [0,3] to the solution of xi = e^{-tau}-int_0^tau e^{-(tau-sigma)}zeta dsigma, zeta' = -zeta+xi, zeta(0) = 1, that is xi' = -xi-zeta, xi(0) = 1. This is

    xi+i zeta = sqrt(2) e^{i pi/4} e^{(-1+i)tau},   zeta = sqrt(2)e^{-tau}sin(tau+pi/4),   xi = sqrt(2)e^{-tau}cos(tau+pi/4).

Here zeta > 0 before tau = 3pi/4 < 3 and zeta < 0 just after, and xi < 0 near tau = 3pi/4. Hence there are g < 1 and alpha_0 < 1 (g fixed from now on) such that for all alpha in [alpha_0,1) the pair (xi,zeta) has the same features: on a small interval J around 3pi/4 xi < 0, and zeta is positive on [0,min J] and negative at max J. The same then holds for the actual (x,y) if s is large. So y has a first zero s' > s, and x(s') < 0.

*Exact zero.* At s' switch to phase III. Then y = 0 from s' on, while t^mu x -> beta', where beta' = b_x for the solution continued with phase III. If beta' > 0, x changes sign, so x(t') = 0 = y(t') for some t' > s'. Return to phase I and repeat with s arbitrarily late.

*beta, beta' > 0.* As in Theorem 3. For alpha\* = alpha take x^0 = 1, y^0 = 0; then beta = beta' = 1/Gamma(1-alpha). For alpha\* = 1 take x^0 = 0, y^0 = 1; under phase I from time 0 on, x, y >= 0 and y >= e^{-t}, so int_0^infty x > 0, and choosing the start times of the phases II late enough keeps the integral above half of this value for all continued solutions and for the final one, by the uniform bound of Lemma 1. QED

**Numerics** (`two_component_test.py`, output `two_component_test.out`; not part of the proof). The window limit (xi,zeta) reaches zeta = 0 with xi < 0 for alpha = 0.99 (1-g = 1e-4, 0.01, 0.03), alpha = 0.95 (1-g = 1e-4, 0.01) and alpha = 0.9 (1-g = 1e-4 only), and does not on [0,60] for alpha = 0.8, 0.7, ..., 0.3 with this control. So this particular switching needs alpha of about 0.9 or more; whether another control works for smaller alpha with only one component of order 1 is not decided.
Full runs from the initial data for (alpha,g) = (0.95,0.998) and (0.99,0.98) give x = y = 0 in three successive cycles, for alpha\* = alpha and for alpha\* = 1. The phase I limits for alpha\* = alpha are 12.853 and 0.25397, equal to the predictions. For alpha\* = 1, alpha = 0.95 the prediction is alpha/Gamma(1-alpha) g/(1-g^2)^2 = 3049.5; the runs give 3075.9, 3061.6, 3055.0 as the step growth is halved twice (`step_check.py`), i.e. first-order convergence to it. The negative control (0.9,0.995) fails, as the window limit predicts.
Facts 1 and 2 of Theorem 5 were tested on a grid (alpha = 0.1, 0.3, 0.5) with no violation. A first version of the script used too coarse a grid for the peak of the spectral density when alpha is near 1 and gave wrong amplitudes for alpha = 0.99; this is corrected.

## 10. What was known, and what remains

* For alpha\* = alpha_m < 1 and time-independent coefficients (C negative semidefinite, in the convention of that paper), Li, Huang and Liu (arXiv:2209.03767, Theorem 2) prove that the H^2 norm is not o(t^{-alpha_m}). That is weaker than a lower bound for all t >= T.
* Li, Liu and Wada (arXiv:2504.18295) treat m = 2 and state the upper bound for general m as a conjecture.
* Positivity for cooperative coupled subdiffusion systems is a known type of result (e.g. BenSalah and Liu, arXiv:2603.11700, of which only the abstract was read); the proof above is self-contained.
* Open here, for general time-dependent coefficients: the optimal constant in Theorem 4 (it lies in [1/2,1]); whether the pointwise bound can fail when all orders are < 1, or with a single component of order 1 and alpha not close to 1.
* "Natural nondegeneracy conditions" is not defined in the source. Whether Theorems 1, 2, 4 and 5 count as a complete answer is a matter of interpretation; hence "partial".
* Prior-art search: GitHub, the public trackers available to us, a local copy of recent arXiv papers and web search gave no solution. Zenodo, the Palomar registry and Semantic Scholar could not be reached.

## References

1. H. Nguyen, T. Nguyen, I. Witt, arXiv:2610.41993.
2. Z. Li, Y. Liu, K. Wada, arXiv:2504.18295; J. Differential Equations 453 (2026), 113826.
3. Z. Li, X. Huang, Y. Liu, arXiv:2209.03767; Fract. Calc. Appl. Anal. 26 (2023), 533-566.
4. M. BenSalah, Y. Liu, arXiv:2603.11700.
5. R. L. Schilling, R. Song, Z. Vondracek, *Bernstein Functions* (complete Bernstein and Stieltjes functions; standard facts, quoted from memory).
