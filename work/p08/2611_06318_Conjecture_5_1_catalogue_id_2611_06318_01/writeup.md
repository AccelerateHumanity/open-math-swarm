# Conjecture 5.1 of arXiv:2611.06318: the threshold equals A exactly under the Joseph-Lundgren condition

**Source.** R. Ben Belgacem, M. Majdoub, *Critical decay and amplitude threshold for a porous medium equation
with a singular weighted source*, arXiv:2611.06318v2, Conjecture 5.1.

**Verdict.** Claimed proof of the whole conjecture, including its last sentence (stated there as an expectation).
The proof works inside the paper's framework: it uses the paper's definition of the solution and its Assumption 2.1,
Lemma 2.6 (comparison with bounded time-dependent supersolutions), and the bounds A <= L_* < infinity
(Theorems 1.7, 1.9). It is not Lean-verified and has not been refereed.

## 0. Setting and statement

N >= 3, m > 1, -2 < σ < 0, `u_t = Δu^m + |x|^σ u^p` on R^N. Notation:

    α_c = (σ+2)/(p-m),  a = α_c m,  q = p/m > 1,  M = N-2-a,  d = N-2-2a = M-a,
    κ = aM = A^{p-m},   Y = A^m = κ^{1/(q-1)},     a(q-1) = σ+2,   aq = a+σ+2.

p_c = m(σ+N)/(N-2), p_** = m(N+2σ+2)/(N-2). For p > m: p > p_c iff M > 0, and p > p_** iff d > 0.
`p satisfies (5.1)` means p > p_** and `d² >= 4(σ+2)M`. φ = min{1,|x|^{-α_c}}.
For η in (0,1), u_η solves (R_η): `∂_t u_η = Δu_η^m + g_η(x,u_η)`, `u_η(0) = u_0 1_{B(0,1/η)}`,
`g_η(x,s) = (|x|²+η²)^{σ/2} s^p/(1+η s^{p-1})`; u = sup_η u_η; T_max(u_0) is the supremum of the T for which
u_η is bounded on (0,T)×R^N uniformly in η. L_* = sup{L>0 : T_max(Lφ) = ∞}.

> **Theorem (Conjecture 5.1).** (I) If p satisfies (5.1), then T_max(Lφ) < ∞ for every L > A; hence L_* = A.
> (II) If p > p_c does not satisfy (5.1), then L_* > A.

In (I), L_* = A follows from the blow-up statement and L_* >= A (Theorem 1.9 of the paper).

# Part I. Blow-up for L > A under (5.1)

Fix L > A and put ϑ = L/A > 1.

## Step 1. An explicit bounded strict subsolution

Let s = d/2, β = (σ+2)/s, γ = 1-β. By (5.1), s² - ds + (σ+2)M = (σ+2)M - d²/4 <= 0. Dividing by sM and using d = M-a,

    γ = 1 - (σ+2)/s >= (a+s)/M > 0.                                                       (1)

So s > σ+2 and 0 < γ < 1. For δ in (0,1] let r = |x|, z = r²+δ², t = z^{s/2}, R = 1+t, and

    V(x) = Y R^{-a/s},      w = ϑ V^{1/m} = L (1+(|x|²+δ²)^{s/2})^{-α_c/s}.

w is smooth, positive, bounded, radial, and

    w <= L (1+|x|^s)^{-α_c/s} <= Lφ,        |x|^{α_c} w -> L  as |x| -> ∞.                  (2)

**Lemma 1.** With K = a+s+2 and e = min{1,(s-σ-2)/2} > 0,
`-ΔV <= (1 + (K/M) δ^{2e}) z^{σ/2} V^q` on R^N.

*Proof.* V' = -Ya r z^{s/2-1} R^{-a/s-1}. Differentiating and replacing r² by z-δ²,

    -ΔV = Ya z^{s/2-1} R^{-a/s-2} { MR + a + s + δ² z^{-1} [ (2-s)R + (a+s) t ] }.          (3)

(Without the δ² term the brace is N R + (s-2)R - (a+s)t = (N+s-2) + Mt, and N+s-2 = M+a+s.)
The term with δ² is at most K R δ²/z. On the other side, since Y^{q-1} = aM,

    F := z^{σ/2} V^q = Ya M z^{σ/2} R^{-a/s-β}.

(i) `Ya z^{s/2-1}R^{-a/s-2}(MR+a+s) <= F`. Since z^{(s-σ-2)/2} = t^γ, this reads t^γ (MR+a+s) <= M R^{1+γ}. By
Bernoulli, (R/t)^γ = (1-1/R)^{-γ} >= 1+γ/R, so M R (R/t)^γ >= MR + γM >= MR+a+s by (1).
(ii) The δ² term divided by F is at most (K/M)(δ²/z)(t/R)^γ. Here t/R <= min(1,t), so
(t/R)^γ <= min(1, z^{(s-σ-2)/2}) <= z^e. As z >= δ² and e <= 1, (δ²/z) z^e <= δ^{2e}. ∎

(For δ = 0 this says that `A(1+|x|^s)^{-α_c/s}`, which lies below S, is a stationary subsolution on R^N∖{0},
exactly because of (5.1).)

Since w^m = ϑ^m V and w^p = ϑ^p V^q, Lemma 1 gives `-Δw^m <= (1+(K/M)δ^{2e}) ϑ^{-(p-m)} z^{σ/2} w^p`. Fix δ with
1+(K/M)δ^{2e} <= ϑ^{(p-m)/2}, and then η_0 in (0,δ], η_0 < 1, with 1+η_0||w||_∞^{p-1} <= ϑ^{(p-m)/2}. As σ < 0,
(r²+η_0²)^{σ/2} >= z^{σ/2}, hence

    Δw^m + g_{η_0}(x,w) >= 0   on R^N.                                                    (4)

## Step 2. Comparison from below

**Lemma 2.** Let u be the solution with datum Lφ. Then u(t) >= w a.e. in R^N for every t in [0,T_max).

*Proof.* Let η <= η_0 and z_η = u_η^m. Then g_η >= g_{η_0}, and g_{η_0} is Lipschitz in s with a constant Λ
(Lemma 2.3 of the paper). Let H_ε(s) = H(s/ε), H smooth, nondecreasing, 0 on (-∞,0], 1 on [1,∞).
Let ρ(x) = exp(-(1+|x|²)^{1/2}); let χ_R be the usual cut-off (1 on B(0,R), 0 off B(0,2R)); 0 <= θ in C_c^∞((0,T)). Put

    Ψ_ε(x,v) = ∫_v^{w(x)} H_ε(w(x)^m - τ^m) dτ  if 0 <= v <= w(x),   0 if v > w(x).

For fixed x, Ψ_ε is convex and C¹ in v, ∂_vΨ_ε = -H_ε(w^m - v^m), and 0 <= Ψ_ε ↑ (w-v)_+ as ε -> 0. By convexity,

    Ψ_ε(u_η(t)) - Ψ_ε(u_η(t-h)) <= -H_ε(w^m - z_η(t)) (u_η(t)-u_η(t-h)).

Multiply by ρχ_Rθ/h, integrate, and use the weak form of (R_η) on [t-h,t] with the test function
ψ = H_ε(w^m-z_η(t))ρχ_Rθ(t). It is bounded, in L²(0,T;H¹), with fixed compact support, since w is smooth and
∇z_η is in L². Letting h -> 0 (the time averages of ∇z_η and g_η(·,u_η) converge in L²_loc and L¹_loc),

    -∫∫ Ψ_ε(u_η) ρχ_R θ' <= ∫∫ ( ∇z_η·∇ψ - g_η(x,u_η)ψ ).

By (4), 0 <= ∫∫( -∇w^m·∇ψ + g_{η_0}(x,w)ψ ). Add the two. The term -∫∫|∇(w^m-z_η)|²H_ε'ρχ_Rθ is <= 0. Where ψ ≠ 0
we have w > u_η and g_{η_0}(x,w)-g_η(x,u_η) <= g_{η_0}(x,w)-g_{η_0}(x,u_η) <= Λ(w-u_η). As ε -> 0 the remaining gradient term
tends to ∫∫(w^m-z_η)_+Δ(ρχ_R)θ, and |Δ(ρχ_R)| <= Cρ for all R >= 1. Also (w^m-u_η^m)_+ <= m||w||_∞^{m-1}(w-u_η)_+.
All integrands are dominated by a constant times ρ, so we may let R -> ∞. With F(t) = ∫(w-u_η(t))_+ρ, which is continuous
because u_η is in C([0,∞);L¹),

    F(t) <= F(0) + C_1∫_0^t F,     C_1 = Cm||w||_∞^{m-1}+Λ independent of η.

By (2), F(0) = ∫(w - Lφ1_{B(0,1/η)})_+ρ <= ∫_{|x|>=1/η} wρ. Since u >= u_η, Gronwall's lemma gives
∫(w-u(t))_+ρ <= e^{C_1t}∫_{|x|>=1/η}wρ -> 0 as η -> 0. ∎

## Step 3. Local bounds for a global solution

Suppose T_max(Lφ) = ∞. Then u is a weak solution on [0,∞), bounded on bounded time intervals.
Let ψ_0 in C_c^∞(R^N), 0 <= ψ_0 <= 1, q' = q/(q-1), ψ = ψ_0^k with k > 2q'. Testing with ξ(t)ψ(x) shows that I(t) = ∫u(t)ψ has an
absolutely continuous representative with I(0) = L∫φψ and

    I' = ∫u^mΔψ + J,   J = ∫|x|^σ u^p ψ.

By Young, u^m|Δψ| <= (1/2)|x|^σu^pψ + C|x|^{-σq'/q}|Δψ|^{q'}ψ^{-q'/q}. The last function is bounded with compact support, since -σ > 0 and
|Δψ| <= Cψ_0^{k-2} with (k-2)q'-kq'/q = k-2q' >= 0. So I' >= J/2 - C_0. By Hölder, J >= cI^p with c > 0 (|x|^{-σ/(p-1)} is locally bounded).
Thus I' >= (c/2)I^p - C_0. If I(t_0)^p > 2C_0/c for some t_0, then I would blow up in finite time; so I is bounded by a constant I_1.
Integrating I' >= J/2-C_0,

    (1/T)∫_0^T ∫|x|^σu^pψ dx dt <= 2(I_1+C_0)     for T >= 1.                              (5)

## Step 4. Time averages converge to a stationary supersolution

Let U_T = (1/T)∫_0^T u(t)^m dt. As q > 1, Jensen gives (1/T)∫_0^T u^p dt >= U_T^q. So, by (5), U_T is bounded in
L^q(B(0,ϱ);|x|^σdx) for every ϱ, T >= 1. By Lemma 2, U_T >= w^m. For 0 <= φ_1 in C_c^∞(R^N), choosing ψ >= φ_1/||φ_1||_∞ in Step 3,

    ∫U_TΔφ_1 + ∫|x|^σU_T^qφ_1 <= (1/T)∫(u(T)-u(0))φ_1 <= C(φ_1)/T   for a.e. T >= 1.        (6)

Take T_n -> ∞ with U_{T_n} ⇀ U weakly in L^q(B(0,ϱ);|x|^σdx) for every ϱ. The first term of (6) converges, because |x|^{-σ}Δφ_1 is bounded with compact
support, and the second is weakly lower semicontinuous. Hence

    ΔU + |x|^σU^q <= 0 in D'(R^N),     U >= w^m a.e.

Let Z(r) be the average of U over the sphere |x| = r. By Jensen again, ΔZ+|x|^σZ^q <= 0 in D'(R^N), and Z >= w^m since w is radial.

## Step 5. Contradiction

Put y(ζ) = e^{aζ}Z(e^ζ) in L^q_loc(R). In D'(R), with (N-1)-2a-1 = d and a(q-1) = σ+2,

    y'' + d y' <= κy - y^q.

By (2), y(ζ) >= e^{aζ}w(e^ζ)^m -> L^m = ϑ^mY. Choose Y_2 in (Y,ϑ^mY); for ζ >= ζ_0 we have y >= Y_2, so
κy-y^q = -y(y^{q-1}-κ) <= -c_2, with c_2 := Y_2(Y_2^{q-1}-κ) > 0. Therefore (e^{dζ}(y'+c_2/d))' <= 0 in D'((ζ_0,∞)), with d > 0. A distribution with
nonpositive derivative is a nonincreasing function; so y' is locally bounded, y is locally Lipschitz, and
y' <= Ce^{-dζ} - c_2/d for ζ >= ζ_0+1. Then y -> -∞, which contradicts y > 0. So T_max(Lφ) < ∞. **Part I is proved.** ∎

*Remark.* Steps 3 to 5 use (5.1) only through d > 0. The condition (5.1) enters in Step 1, that is, in the existence of a bounded subsolution
with tail above A that lies below Lφ for L close to A. Part II shows that no such function exists when (5.1) fails.

# Part II. L_* > A when p > p_c and (5.1) fails

Now M > 0, κ > 0, and either d <= 0, or d > 0 and d² < 4(σ+2)M = 4(q-1)κ.
We construct a self-similar supersolution with tail constant larger than A. Let

    θ = α_c(m-1)+2,   b = 1/θ,   α = α_c/θ,

(b is the exponent called β in the paper) and U(τ,x) = τ^{-α}f(|x|τ^{-b}). Then U_τ - ΔU^m - |x|^σU^p = -τ^{-α-1}P[f](|x|τ^{-b}), where

    P[f] = Δf^m + ξ^σf^p + αf + bξf',      αf + bξf' = bξ^{1-α_c}(ξ^{α_c}f)'.

We want f > 0 bounded with P[f] <= 0 weakly and ξ^{α_c}f -> A_1 > A.

## Step 6. The regular steady state exceeds S

Let V be the solution of ΔV+r^σV^q = 0 with V(0) = 1 (Lemma 2.7 of the paper), positive on [0,R_1), and y(s) = e^{as}V(e^s), so
y''+dy' = κy-y^q, with (y,y') -> (0,0) as s -> -∞ and y' > 0 near -∞.

**Lemma 3.** y(s_2) > Y for some s_2 < log R_1.

(This is in the paper's proof of Proposition 1.3; here is a short proof.) *Proof.* Suppose y <= Y. If y = Y at a point, then y' = 0 there and y ≡ Y by
uniqueness, which is absurd. So 0 < y < Y, and y'' = κy-y^q > 0 at every critical point. As y' > 0 near -∞, there is no first critical point, so y' > 0
throughout. If R_1 < ∞, y would tend to 0 at log R_1; so R_1 = ∞. Then y tends to an equilibrium in (0,Y], that is, to Y, and y' -> 0
(y' is integrable, and it is uniformly continuous because y'+dy has a bounded derivative).
If d <= 0: E = y'²/2 - κy²/2 + y^{q+1}/(q+1) has E' = -dy'² >= 0 and E(-∞) = 0, but E(∞) = κY²(1/(q+1)-1/2) < 0, a contradiction.
If d > 0: v = Y-y > 0 tends to 0 and v''+dv'+(q-1)κv = h with |h| <= Cv² for large s. With v = e^{-ds/2}v_1,
v_1''+((q-1)κ-d²/4-h/v)v_1 = 0, whose coefficient tends to (q-1)κ-d²/4 > 0. By Sturm comparison v_1 has zeros, a contradiction. ∎

## Step 7. Inner branch

Choose μ > 0 and ν in (0,1/2) with ŷ(s_2) > (1+ν)Y, where ŷ = (1+μ)^{-1/(q-1)}y. Let s_1 < s_2 be the first point with ŷ(s_1) = Y/2.
For ℓ > 0 put

    F_in(ξ) = (1+μ)^{-1/(q-1)} ℓ^a V(ℓξ),   f_in = F_in^{1/m},   ξ_i = e^{s_i}/ℓ  (i = 1,2).

Then ΔF_in = -(1+μ)ξ^σF_in^q and ξ^aF_in(ξ) = ŷ(log(ℓξ)). F_in is decreasing, so bξf_in' <= 0 and
P[f_in] <= f_in(α - μξ^σf_in^{p-1}). On (0,ξ_2], f_in(ξ) >= f_in(ξ_2) >= Aξ_2^{-α_c} and ξ^σ >= ξ_2^σ, so
ξ^σf_in^{p-1} >= A^{p-1}ξ_2^{σ-α_c(p-1)}. The exponent is negative. Fix ℓ so large that this is >= α/μ. Then P[f_in] <= 0 on (0,ξ_2].

## Step 8. Outer branch

Look for F_out = f_out^m = Yξ^{-a}(1+εh(ξ)) on [ξ_1,∞) with ε > 0 small. A direct computation, using Y^{q-1} = κ and α_c+θ = a+2, gives

    P[f_out] = εYξ^{-a-2} { 𝓛h + ε r_ε },    𝓛h = ξ²h'' + (N-1-2a)ξh' + (q-1)κh + c_0ξ^{θ+1}h',   c_0 = bA/(mY) > 0,

where, for ε||h||_∞ <= 1/2, |r_ε| <= C(h² + ξ^{θ+1}|h'||h|).
Let C_1 = θ(θ+1)+|N-1-2a|θ+(q-1)κ, choose K with c_0Kθ = (q-1)κ+2, and Ξ > ξ_1 with C_1KΞ^{-θ} <= 1. On [Ξ,∞) put h = 1+Kξ^{-θ}. Then
c_0ξ^{θ+1}h' = -c_0Kθ, so 𝓛h <= -c_0Kθ+(q-1)κ+C_1Kξ^{-θ} <= -1. On [ξ_1,Ξ] let h solve the linear regular equation 𝓛h = -1 with h, h' matched at Ξ.
Then h is C¹ and piecewise C² on [ξ_1,∞), h and ξ^{θ+1}h' are bounded, h -> 1 at infinity, and 𝓛h <= -1. So for all small ε > 0,

    P[f_out] <= 0 on [ξ_1,∞),    ε||h||_∞ <= ν,    ξ^{α_c}f_out -> A_1 := A(1+ε)^{1/m} > A.

The sign of h inside [ξ_1,Ξ] does not matter.

## Step 9. Gluing

At ξ_1: ξ^aF_in = Y/2 < (1-ν)Y <= ξ^aF_out. At ξ_2: ξ^aF_in > (1+ν)Y >= ξ^aF_out. Let ξ_* in (ξ_1,ξ_2) be the first point of [ξ_1,ξ_2] with F_in = F_out, and let
f = f_in on [0,ξ_*], f = f_out on [ξ_*,∞). Since F_in-F_out < 0 on [ξ_1,ξ_*) and vanishes at ξ_*, F_in'(ξ_*) >= F_out'(ξ_*): the jump of (f^m)' is
<= 0, the supersolution sign. At the origin |(f^m)'| <= Cξ^{σ+1}, so the flux through |ξ| = r is O(r^{N+σ}) -> 0, there is no point mass,
and f^m is in H¹_loc (2σ+2 > -N). Hence f is positive, bounded, continuous, and for nonnegative test functions

    ∫∇f^m·∇φ_1 >= ∫(|ξ|^σf^p + αf + bξf')φ_1.                                           (7)

## Step 10. Conclusion

Let L in (A,A_1). Since ξ^{α_c}f -> A_1, there is ξ_L >= 1 with ξ^{α_c}f(ξ) >= L for ξ >= ξ_L. For τ > 0,
|x|^{α_c}U(τ,x) = ξ^{α_c}f(ξ) at ξ = |x|τ^{-b} (as α = bα_c). So U(τ,x) >= L|x|^{-α_c} for |x| >= ξ_Lτ^b, and
U(τ,x) >= τ^{-α}min_{[0,ξ_L]}f for |x| <= ξ_Lτ^b. For τ = τ_0 small, the last quantity is >= L, and therefore U(τ_0,·) >= Lφ.

Apply Lemma 2.6 of the paper to 𝒰(t,x) = U(τ_0+t,x). (U1): 𝒰 is positive, bounded by τ_0^{-α}||f||_∞, continuous in t with values in L¹_loc, 𝒰^m is in
L²(0,T;H¹_loc), and ∂_t𝒰 = -τ^{-α-1}(αf+bξf') with ξf' locally bounded. (U2) is (7) rescaled. (U3) was just shown. Hence
u <= 𝒰 <= τ_0^{-α}||f||_∞ on (0,T_max), and the blow-up alternative of Assumption 2.1(A) gives T_max(Lφ) = ∞. So
L_* >= A_1 > A. **Part II is proved.** ∎

## Checks

* `check_subsolution.py`: Lemma 1 for 300 random parameter sets satisfying (5.1), δ in {0, 10^{-3}, 0.1, 1}, seven radii, with ΔV computed by numerical
  differentiation at 40 digits. Largest excess of the left side over the right side, relative to F: 2.2e-17, which is differentiation error.
* `check_profiles.py`: an independent test. It integrates the forward self-similar profile equation and computes ξ^{α_c}f at ξ = 40 for 25 central values. In
  three cases with (5.1) the maximum is A up to the integration error (ratio 0.9999994 to 1.0000000); in three cases without (5.1) (p > p_**) it is A times 1.0006, 1.0022, 1.0026. Exact
  profiles with tail above A would contradict Part I in the first group and imply L_* > A in the second. So this agrees with both parts.
* `check_construction.py`: builds the pieces of Steps 6 to 8 for three parameter sets (one with p < p_**) and checks the outer inequality. The construction is
  only qualitative: the gain A_1/A-1 was 0.04 in one case and about 1e-30 in the two others, because h grows very fast towards ξ_1.
* These are floating-point checks, not proofs. No simulation of the evolution equation was made.

## What the proof rests on, and what is uncertain

* From the paper, quoted and not reproved: Assumption 2.1 (existence, monotone limit, blow-up alternative, which come from Iagar-Laurençot), Lemma 2.3, local existence in
  Lemma 2.7, Lemma 2.6 (Part II only), Theorem 1.9 and L_* < ∞. I read the proofs of Lemmas 2.4 and 2.6 in the paper and found no gap in the cases used; I did not check Iagar-Laurençot.
* The step that most deserves a referee's attention is Lemma 2 (comparison from below). It is the mirror image of the paper's Lemma 2.6 for a smooth stationary subsolution.
* **Lean.** `draft.lean` compiles with three `sorry`s: blow-up for L > A, global existence for L < A (Theorem 1.9 of the paper), and Part II. It contains the statement, the inequality
  (i) of Lemma 1 (`key_inequality`) proved, and the deduction of L_* = A. The result is **not** Lean-verified. The missing parts need Sobolev-space and
  parabolic comparison tools that Mathlib does not have.

## Prior art

Searches of 25 December 2026: the arXiv number in GitHub issues and repositories, public trackers and a local copy of recent arXiv papers gave nothing; three web searches
(title, authors, content) returned only the paper itself and unrelated work. GitHub searches by content failed (quota). Zenodo, the Palomar registry and Semantic Scholar could not be opened.
A scouting note of this project had suggested the multiples ϑu_b (ϑ > 1) of regular steady states as subsolutions, with a time-monotone limit. The explicit subsolution, the time-average argument and Part II
are new to this file; I did not check whether these devices appear elsewhere. The semilinear counterpart of Part II is due to Souplet-Weissler, as reported in the paper.

## References

1. R. Ben Belgacem, M. Majdoub, arXiv:2611.06318v2.
2. R. G. Iagar, Ph. Laurençot, *A parabolic Hardy-Hénon equation with quasilinear degenerate diffusion* (reference [29] of 1; used only through 1).
