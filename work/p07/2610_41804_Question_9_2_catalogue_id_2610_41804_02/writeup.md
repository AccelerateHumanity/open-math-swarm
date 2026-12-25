# The ordering of the toroidal and poloidal Sobolev–curl constants

**Source.** J. Mederski, *Critical curl extremals and the hyperbolic plane*, arXiv:2610.41804v1, Question 9.2: "For p ≠ 3/2, which of S^T_{p,curl} and S^S_{p,curl} is smaller? The duality identities relate opposite classes at p and p̂ and do not determine their ordering at a fixed exponent. Does either restricted class attain the unrestricted constant at p = 2 or at p = 6/5?"

**Theorem.** S^T_{p,curl} < S^S_{p,curl} for 3/2 < p < 3, and S^S_{p,curl} < S^T_{p,curl} for 1 < p < 3/2.

**Verdict: partial.** The first question is answered for every p (computer-assisted proof: ball arithmetic and an exact polynomial certificate; not peer reviewed, not verified in Lean). For the second question we only get: since S_{p,curl} ≤ min(S^T, S^S), the *poloidal* class does not attain the unrestricted constant at p = 2, nor at any p in (3/2,3), and the *toroidal* class does not attain it at p = 6/5, nor at any p in (1,3/2). Whether the toroidal class attains it at p = 2 (equivalently, by duality, the poloidal class at p = 6/5) stays open.

**Used from the literature.** (P1) Duality: (S^S_p)^{1/p} = (S^T_{p̂})^{1/p̂}, p̂ = 3p/(4p−3) (paper, Theorem 2.2). (P2) For toroidal fields the gauge correction vanishes (Lemma 2.4; the angular argument works for every p). (P3) At p = 3/2 there is a minimizer A = ρ^{-1}ψ_* e_θ, where ψ_* = ψ_{a_*} is the unique rapidly decaying radial solution, and the trichotomy in the initial value a (Theorem 3.2). (P4) The sharp isoperimetric inequality L² ≥ 4πM + M² in H², and the sharp Sobolev inequality ‖∇f‖_{L^p(R³)} ≥ Sob_p ‖f‖_{p*} (Aubin, Talenti).

## 0. Notation

p* = 3p/(3−p). For 1 < p < 3 put **b = 3/p − 2 ∈ (−1,1)**. Then 1/p = (2+b)/3, 1/p* = (1+b)/3, p = 3/2 is b = 0, and p̂ has parameter −b. Let s(p) = (S^T_p)^{1/p}. By (P1) the Theorem says

> **s(p) > s(p̂) for every p ∈ (1,3/2), i.e. b ∈ (0,1).**  (0.1)

(If p < 3/2: (S^S_p)^{1/p} = s(p̂) < s(p) = (S^T_p)^{1/p}. If p > 3/2, exchange p and p̂.)

For ψ on {ρ>0} and A = ρ^{-1}ψ e_θ we have |∇×A| = |∇ψ|/ρ. By (P2)

s(p) = inf (2π)^{1/3} (∫∫|∇ψ|^p ρ^{1−p} dρdz)^{1/p} / (∫∫|ψ|^{p*} ρ^{1−p*} dρdz)^{1/p*}.  (0.2)

For p ≤ 3/2 the infimum may be taken over ψ ∈ C_c^∞({ρ>0}): cut off at infinity and mollify; a smooth toroidal field has ψ = O(ρ²), ∇ψ = O(ρ), and a cutoff in ε<ρ<2ε costs O(ε²) in the energy. Every ψ of finite energy that gives an admissible field gives an upper bound.

On H² = {ρ>0} let dV = ρ^{-2}dρdz, Y = ∇_g log ρ. Then |Y| = 1 and div_g Y = −1. Put φ = ρ^bψ. Since bp = 3−2p and bp* = 3−p*,

s(p) = inf (2π)^{1/3} ‖∇_gφ − bφY‖_{L^p(dV)} / ‖φ‖_{L^{p*}(dV)}.  (0.3)

Let S = s(3/2). In geodesic polar coordinates the ball of radius t has area M = 2π(cosh t −1), perimeter P = 2π sinh t and M/P = tanh(t/2) =: θ(t). Write θ̂(x) = x + κ(1−x²) with **κ = 2/15**; θ̂ is increasing on [0,1].

The proof of (0.1) has two parts: 0 < b ≤ 1/4 (Sections 1–4) and 1/4 ≤ b < 1 (Section 5).

## 1. An elementary inequality

**Lemma 1.** Let 4/3 ≤ p ≤ 3/2, θ ∈ [0,1), e ≥ 0, a_1 = (1+θ)/2, a_2 = (1−θ)/2, 0<λ<1. Then
λ|a_1/λ − e|^p + (1−λ)(a_2/(1−λ) + e)^p ≥ (1 − θ̂(θ)e)_+^p.

*Proof.* The p-th root of the left side is a power mean, so it is nondecreasing in p; the right side to the power 1/p does not depend on p. So take p = 4/3. For g,h ≥ 0 tangent lines to the convex functions |·|^{4/3} at g³ and h³ give, for x ≥ 0,
|x−e|^{4/3} ≥ (4/3)g x − (g⁴/3 + (4/3)eg), (x+e)^{4/3} ≥ (4/3)h x − (h⁴/3 − (4/3)eh).
Let g = m(1−x), h = m(1+x) with x ∈ [0,1] (now a parameter), m>0, and e = m³x(1+x²). Then h⁴−g⁴ = 4e(g+h), the two intercepts agree, and averaging gives
LHS ≥ (4/3)(a_1g+a_2h) − [m⁴(1+2x²−3x⁴)]/3 = m[(4/3)(1−θx) − m³(1−x²)(1+3x²)/3] =: F.
Choose m³ = N/D with N = 1+3x²+2θx, D = 1+2x²+9x⁴. With B = 4(1−θx)D − N(1−x²)(1+3x²) we have F³ = NB³/(27D⁴), and F ≥ (1−θ̂e)_+^{4/3} follows from B ≥ 0 and

N B³ − 27 (D − θ̂(θ) x(1+x²)N)⁴ ≥ 0 on [0,1]².

`lemma_poly.py` proves both in exact rational arithmetic: the polynomial is x(1−θ) times one whose Bernstein coefficients are ≥ 0 after one or two bisections. As x runs over [0,1], e = x(1+x²)N/D runs continuously from 0 to e_1 = (2+θ)/3, so all e ≤ e_1 are covered. For e ≥ e_1 use g = 0, h = (4e)^{1/3} (both intercepts are 0): LHS ≥ (4/3)a_2(4e)^{1/3}, which increases in e and equals F(x=1) at e_1, while the right side decreases. ∎

## 2. Reduction to one dimension

**Lemma 2.** Let 0 < b ≤ 1/4 and 0 ≤ φ, where φ = ρ^bψ_+ for a real ψ ∈ C_c^∞(H²). Let φ* be the decreasing hyperbolic rearrangement of φ as a function of t. Then
∫|∇φ − bφY|^p dV ≥ ∫_0^∞ h^p 2π sinh t dt, h = (|φ*'| − bθ̂(θ(t))φ*)_+.

*Proof.* Let v>0 be a regular value of ρ^bψ (almost every v), Ω = {φ>v}, Γ = ∂Ω, n = −∇φ/|∇φ|, x = |∇φ|, y = n·Y ∈ [−1,1], c = bv, M(v) = V(Ω), L = length(Γ), m = ∫_Γ ds/x. By Sard's theorem the critical set contributes a singular measure, so m = −M'(v) for a.e. v. The divergence theorem gives
∫_Γ y ds = ∫_Ω div Y dV = −M.
On Γ, |∇φ−cY|² = x²+2cxy+c². Its power p/2<1 is concave in y, so it is at least ((1−y)/2)|x−c|^p + ((1+y)/2)(x+c)^p. By coarea the energy density at level v is E(v) = ∫_Γ|∇φ−cY|^p ds/x. Jensen's inequality on the measures ((1∓y)/2)ds/x, of masses m_1+m_2 = m and first moments (L+M)/2, (L−M)/2, gives
E(v) ≥ m_1|(L+M)/(2m_1) − c|^p + m_2((L−M)/(2m_2)+c)^p.
(L > M by isoperimetry, so m_1,m_2>0.) Lemma 1 with θ = M/L, e = cm/L, λ = m_1/m gives E(v) ≥ m(L/m − θ̂(M/L)bv)_+^p. This increases in L, and L ≥ P(M), so
E(v) ≥ m(P/m − θ̂(M/P)bv)_+^p.
Now P/m = |φ*'(t)| where φ*(t) = v, and m dv = P dt. φ* is locally Lipschitz (standard); where φ*' = 0, h = 0. Integrate in v. ∎

Let Θ(t) = 2 log cosh(t/2) + 2κ tanh(t/2), so Θ' = θ̂(θ(t)). From −(e^{bΘ}φ*)' ≤ e^{bΘ}h and compact support, φ* ≤ T_b h, where
T_b h(t) = ∫_t^∞ e^{b(Θ(s)−Θ(t))} h(s) ds.
Let K_b be the norm of T_b : L^p → L^{p*} for the measure 2π sinh t dt on (0,∞), 1/p = (2+b)/3, 1/p* = (1+b)/3. A signed ψ is treated by its positive and negative parts, since (D_++D_-)^{p/p*} ≤ D_+^{p/p*}+D_-^{p/p*}. So

**s(p) ≥ (2π)^{1/3}/K_b for 0 < b ≤ 1/4.**  (2.1)

## 3. Interpolation

T_z, z ∈ C, is an analytic family of operators with kernel e^{z(Θ(s)−Θ(t))}1_{s>t}; |T_{x+iy}h| ≤ T_x|h|. By Stein's interpolation theorem log K_b is convex in b on [0,1). At b = 0, T_0h is a radial function on H² with gradient |h|, so K_0 ≤ (2π)^{1/3}/S. Put b_1 = 3/8 and σ_1 = (2π)^{1/3}·(lower bound of 1/K_{b_1}). Then

**s(p) ≥ S e^{−ηb}, η = (8/3) log(S/σ_1), 0 < b ≤ 1/4.**  (3.1)

*Bound of K_{b_1}.* Here p_1 = 24/19, p_1* = 24/11. Let h ≥ 0, 𝒜 = e^{−b_1Θ}, T_{b_1}h = 𝒜χ, χ(t) = ∫_t^∞ h/𝒜. Let M(t) = ∫_0^t 𝒜^{p*}2π sinh, define R by 4πR³/3 = M(t) and regard χ as a radial function on R³. Then ‖T_{b_1}h‖_{p*} = ‖χ‖_{L^{p*}(R³)} and
‖h‖_p ≥ (c/ω)‖∇χ‖_{L^p(R³)}, ω = (36π)^{1/3}, c = inf_t W/M^{2/3}, W = 2π sinh t · 𝒜^{1+p*(1−1/p)}.
So 1/K_{b_1} ≥ (c/ω)Sob_{p_1}. `cert_sigma.py` (ball arithmetic, the range of t cut into 120000 cells, both ends by hand estimates in the file) gives c ≥ 2.65385, σ_1 ≥ 4.72259. With S from Section 4, **η ≤ 0.16507**.

## 4. Upper bounds for s(p̂), 0 < b ≤ 1/4

For a fixed ψ write log of the quotient (0.2) at p̂ as N_1 − N_2, N_1 = log‖ |∇ψ|/ρ ‖_{p̂}, N_2 = log‖ψ/ρ‖_{p̂*} (norms on R³). Both are convex in the reciprocal exponent, hence in b. So on a cell [b_j,b_{j+1}], N_1 lies below its chord and N_2 lies above the extension of a chord from the left. This gives an affine upper bound, and it has to be compared with log S − ηb at the two ends only.

For radial ψ = f(t), with μ_s(t) the mean of ρ^s over the circle of radius t about (1,0) (μ_s = 2F1(s,1−s;1;(1−cosh t)/2)),
‖|∇ψ|/ρ‖_p^p = 4π²∫|f'|^p μ_{3−2p} sinh t dt, ‖ψ/ρ‖_q^q = 4π²∫|f|^q μ_{3−q} sinh t dt.

**0 < b ≤ 1/20, ψ = ψ_*** (`cert_near.py`). In r = (e^{2t}−1)/2 the profile solves v' = −J²/r², J' = rKv², K = (1+2r)^{−3/2}. Let 𝒫 = J³/r + r²Kv³ − Jv. Then 𝒫' = v³r(1−r)(1+2r)^{−5/2}. This is < 0 for r>1. At a zero of v, 𝒫>0; for the rapid solution 𝒫 → 0. Hence, using the trichotomy (P3): if v>0 on (0,r] and 𝒫(r)<0 for some r>1, then a<a_*; if v(r)<J(r)²/r, then v reaches 0 and a>a_*. Validated Taylor integration with these tests gives a_* = 2.188859935(±3·10⁻¹⁰). For ψ_*, 𝒫 ≥ 0 on r ≥ 1; this gives rv ≤ J_∞² and J_∞^{−3} ≥ J(R_0)^{−3} − 2√2 R_0^{−3/2}, which controls the tails. (With y = rv: yJ ≤ J³+Ky³. As long as y ≤ 2J² and 4KJ³ < 1/2, y ≤ J²/(1−4KJ³) < 2J², so y stays on this branch by continuity, and J' ≤ 4KJ⁴/r there.) Results: ∫ψ_*³ sinh = 3.2124064, **S = (4π²·3.2124064)^{1/3} ∈ 5.02415935 ± 10⁻⁸** (the paper has I_* ≈ 3.21240637), and, with cells of length 1/100, log s(p̂) ≤ log S − **0.16568** b on (0,1/20] (at b = 0 the affine bound equals log S).

**1/20 ≤ b ≤ 1/4** (`cert_mid.py`). Trial functions f = cosh^{−k}t·(1+α tanh²t+β tanh⁴t), eight cells, parameters in the file: s(p̂) < S e^{−0.1653b} on every cell (smallest margin 7·10⁻⁴ in the logarithm).

As 0.16507 < 0.1653 < 0.16568, (3.1) gives (0.1) for 0 < b ≤ 1/4.

## 5. The range 1/4 ≤ b < 1

**Lower bound.** Let γ = 2p*/3 = 2/(1+b) ∈ (1,8/5] and
C(γ) = inf ∫_{∂Ω}ρ^{1−γ}ds / (∫_Ωρ^{1−3γ/2}dρdz)^{2/3}
over bounded smooth open Ω with closure in {ρ>0} (Euclidean ds). For 0 ≤ ψ (positive part of a C_c^∞ function), regular v, M(v) = ∫_{ψ>v}ρ^{1−p*}, Hölder's inequality on {ψ=v} gives
∫ρ^{1−γ}ds ≤ (∫|∇ψ|^{p−1}ρ^{1−p}ds)^{1/p}(∫ρ^{1−p*}|∇ψ|^{−1}ds)^{1−1/p}
(the exponents match because (1−1/p)p* = γ−1). By coarea ∫∫|∇ψ|^pρ^{1−p} ≥ ∫(C(γ)M^{2/3})^p(−M')^{1−p}dv. This is (C(γ)/ω)^p∫|∇χ|^p for the radial decreasing χ on R³ with |{χ>v}| = M(v). Hence

**s(p) ≥ (2π)^{1/3}(C(γ)/ω) Sob_p.**  (5.1)

**Lower bound of C(γ).** By subadditivity of M ↦ M^{2/3} take Ω connected, and by dilation let its projection to the ρ-axis be (r,1). Let E(ρ) = −∫_ρ^1u^{1−3γ/2}du and 𝒮(ρ) = ρ^{γ−1}(1+λE(ρ)), with λ>0 such that 𝒮 ≥ −1 on [r,1]; 𝒮 ≤ 1 is automatic. Since 1 ≥ 𝒮n_ρ + √(1−𝒮²)|n_z| and (ρ^{1−γ}𝒮)' = λρ^{1−3γ/2}, and every line ρ = const in (r,1) crosses ∂Ω at least twice,
∫_{∂Ω}ρ^{1−γ}ds ≥ λM + K, K = 2∫_r^1ρ^{1−γ}√(1−𝒮²)dρ, so C-quotient ≥ 3K^{1/3}(λ/2)^{2/3}.
For r ≥ 7/10 use instead ∫ds ≥ L, area ≤ min(L²/4π,(1−r)L/2): quotient ≥ r^{γ−2/3}(8π/(1−r))^{1/3}.

**Upper bound of s(p̂).** Trial ψ = cosh^{−k}t = (2ρ/(1+|x|²))^k with k = k(b) between 2.4 and 5, bounds on cells as in Section 4, with N_2 in closed form (Beta functions).

`cert_far.py` cuts [1/4,1] into 91 cells in b (last cell [99/100,1], where Sob_p is bounded below using ((3−p)/(p−1))^{1−1/p} ≥ 1), and on each proves with ball arithmetic, for all γ and all r in cells, that (5.1) exceeds the upper bound of s(p̂). All cells pass (`far.out`); the smallest ratio of the bound for C(γ) to the value needed is above 1.016. This gives (0.1) for 1/4 ≤ b < 1. ∎

Example, p = 2 (b = 1/2 at p̂ = 6/5): the certified cell around b = 1/2 gives (S^T_2)^{1/2} = s(2) ≤ 4.457 and (S^S_2)^{1/2} = s(6/5) ≥ 1.09·4.456 > 4.85. In floating point the two bounds are 4.31 (better trial function) and 5.04.

## 6. Checks, limits, sources

* Reproduce: `python3 lemma_poly.py; python3 cert_near.py; python3 cert_sigma.py; python3 cert_mid.py 0.1653; python3 cert_far.py` (python-flint, sympy, numpy; about two minutes). Outputs are saved as `*.out`. In `cert_far.py` floating point only proposes λ; every inequality used is then checked in Arb. The brute-force constant κ in Lemma 1 is 0.1313 at b = 1/4, against 2/15 used.
* `sanity.py` tests Lemma 2 in floating point on random non-radial functions.
* The brief's trial value 4.434 for s(2) is not optimal in the larger family used here (4.308), and the claim s'/s = −0.2346 at p = 3/2 agrees with our slope −0.1760 in b (db/dp = −4/3).
* Uncertain: the argument is new, was checked only by its author (an AI system), relies on a recent preprint for (P1)–(P3), and on the correctness of Arb/python-flint and of the scripts.
* Not settled: whether the toroidal class attains the unrestricted constant at p = 2.
* Lean: `draft.lean` contains definitions and the statement of the ordering; the proof is `sorry`.
* Prior art: project lookup (trackers, GitHub, local arXiv copy) and web searches found no earlier answer. Zenodo, the Palomar registry and Semantic Scholar could not be opened.

**References.** J. Mederski, arXiv:2610.41804v1 (read: Sections 1–4, 8, 9). J. Mederski, A. Szulkin, *Optimizers in Sobolev-curl inequalities*, arXiv:2511.01432 (attainment; cited through the former). E. M. Stein, *Interpolation of linear operators* (1956); T. Aubin, G. Talenti (1976), sharp Sobolev inequality (standard results, not re-read).
