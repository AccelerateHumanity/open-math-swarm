# Adiabatic solitary waves for the NLS with damping a/(1+t): proof of Conjecture 7.1 of arXiv:2611.14403

**Source.** M. Hamouda, M. Majdoub, *Scattering thresholds for the NLS equation with polynomially decaying damping*, arXiv:2611.14403, Conjecture 7.1.

**Verdict.** Claimed proof (by hand, not refereed; only the bootstrap of Section 5 is checked in Lean). The existence statement is proved for all N>=1, a>0, 1<p<p_s(a), omega>0, in a stronger form (no phase infimum, with a rate). Section 7 deals with the "consequently" sentence.

## 0. Statement

(1.1), theta=1: `i u_t + Δu + i a(1+t)^{-1} u = -|u|^{p-1}u` on (0,∞)×R^N. Put `v=(1+t)^a u`, so `i v_t+Δv+h(t)|v|^{p-1}v=0`, `h=(1+t)^{-a(p-1)}`. Let `σ=N(p-1)/2`, `β=2a(p-1)/(4-N(p-1))`, `p_s(a)=1+4/(N+4a)`, `p_ns(a)=1+2/(N+2a)`. For p>1: `p<p_s(a)` iff `p<1+4/N` and `0<β<1/2`. `R=R_ω` is the positive radial solution of `-ΔR+ωR=R^p`, `τ(t)=((1+t)^{1-2β}-1)/(1-2β)` and
`v_app = e^{iωτ}(1+t)^{-Nβ/2} exp(iβ|x|²/(4(1+t))) R((1+t)^{-β}x)`.

**Theorem 1.** Let a>0, N>=1, 1<p<p_s(a), ω>0. There is a radial solution u∈C([0,∞);H¹) of (1.1), with u(0)∈Σ={f∈H¹: |x|f∈L²}, such that `||(1+t)^a u(t)-v_app(t)||_{L²} = O((1+t)^{-(1-2β)})`. In particular the limit in Conjecture 7.1 holds, and u does not scatter in L² (Propositions 7.2 and 7.4 of the paper).

## 1. Notation and standard facts

`κ=1-2β>0`, `c=β(1-β)/(4κ²)`, new time `s=τ+1/κ ∈[1/κ,∞)`, `q(s)=c s^{-2}`. Since `q(τ)=β(1-β)/(4(1+κτ)²)`, Proposition 7.1 of the paper says that
`v(t,x)=(1+t)^{-Nβ/2}exp(iβ|x|²/(4(1+t))) Z(s,(1+t)^{-β}x)` solves the v-equation iff

(1) `i Z_s + ΔZ + f(Z) + q(s)|y|²Z = 0`, `f(z)=|z|^{p-1}z`.

The map v→Z is an L² isometry at each time. `<g,h>=Re∫g \bar h`. "Radial" means even if N=1.

(F1) p<1+4/N: the v-equation (0<h<=1 smooth on [0,∞)) is globally well posed, forward and backward on [0,T], in L² (Y. Tsutsumi; Cazenave, Ch. 4), with continuity of data→C([0,T];L²). H¹, Σ and radial symmetry propagate. Hence (1) is globally well posed in Σ on compact subintervals of [1/κ,∞), in both directions.

(F2) Mass is conserved. For Σ solutions of (1),
`d/ds [½||∇Z||² - ||Z||_{p+1}^{p+1}/(p+1) - (q/2)||yZ||²] = -(q'/2)||yZ||²`
(usual regularisation, as for the energy and virial laws in Cazenave, Ch. 6).

(F3) R is C², positive, radial; `|∇R|<=CR`, `R'(r)/R(r)→-√ω`. `L_+=-Δ+ω-pR^{p-1}`, `L_-=-Δ+ω-R^{p-1}`. On radial functions ker L_+={0} (Weinstein, Kwong); ker L_-=span R. `L_+(∂_ωR)=-R` with `∂_ωR=ω^{-1}(R/(p-1)+½y·∇R)`, so `<L_+^{-1}R,R>=-½ d/dω||R_ω||²≠0`, since `||R_ω||²=ω^{(2-σ)/(p-1)}||R_1||²` and σ<2. Weinstein's coercivity for p<1+4/N: there are c_0,C_0>0 with, for radial δ=δ_1+iδ_2∈H¹,

(2) `<L_+δ_1,δ_1>+<L_-δ_2,δ_2> >= c_0||δ||²_{H¹} - C_0(<δ,R>²+<δ,iR>²)`.

(F4) f is C¹ on C=R², `|f'(z)|<=C|z|^{p-1}`, and `|f'(z)-f'(z')|<=C|z-z'|^{p-1}` if p<=2, `<=C(|z|+|z'|)^{p-2}|z-z'|` if p>2.

Class 𝒴: radial C¹ functions g with `|g|+|∇g|<=C(1+|y|)^m R` for some C,m. Then |y|²𝒴⊂𝒴, and R^p·Π(g_i/R)∈𝒴 for g_i∈𝒴.

**Lemma 2.** If g∈𝒴 (real), the radial solution w∈H² of L_+w=g is in 𝒴. If also <g,R>=0, the radial solution w⟂R of L_-w=g is in 𝒴.

*Proof.* w exists since 0 is not in the essential spectrum [ω,∞) and by (F3). Local elliptic regularity gives w∈C¹. Let |g|<=C(1+r)^mR, ψ=r^{m+1}R. For r large,
`L_+ψ = r^{m+1}(1-p)R^p + 2(m+1)r^m|R'| - (m+1)(m+N-1)r^{m-1}R >= c r^mR`, because |R'|>=(√ω/2)R and R^{p-1} decays exponentially (for L_- the first term is 0). For r>=r_0, ω-pR^{p-1}>=ω/2, so the maximum principle holds outside B(r_0) for functions in H¹; with C' large, C'ψ±w>=0 on |y|=r_0 and L_±(C'ψ±w)>=0 outside, so |w|<=C'ψ. The interior estimate `|∇w(x)|<=C sup_{B_1(x)}(|w|+|Δw|)` and sup_{B_1(x)}R<=CR(x) give the bound for ∇w. ∎

## 2. Approximate solutions of arbitrary order

**Proposition 3.** For every J>=2 there are real a_j,b_j∈𝒴 and θ_j∈R (2<=j<=J) such that, with
`A(s)=R+Σ_{j=2}^J s^{-j}(a_j+ib_j)`, `ν(s)=ω+Σ_{j=2}^Jθ_js^{-j}`, the function

(3) `E := iA_s+ΔA-νA+f(A)+q|y|²A`

satisfies, for some C,m and all large s, `|E|+|∇E|<=C s^{-J-1}(1+|y|)^mR^{1/2}`.

*Proof.* Set a_0=R, a_1=b_1=b_0=0, θ_1=0. With ζ=Σ_{j>=2}s^{-j}(a_j+ib_j)/R, `f(R+Rζ)=R^p g(ζ)`, `g(ζ)=|1+ζ|^{p-1}(1+ζ)`, which is real-analytic in (Re ζ,Im ζ) for |ζ|<1. Its linear part is pζ_1+iζ_2. Let G_j be the coefficient of s^{-j} in R^p(g(ζ)-1-pζ_1-iζ_2); it depends only on a_i,b_i with i<=j-2, and is in 𝒴. Vanishing of the coefficient of s^{-j} in (3) means

- (3a) `L_+a_j = (j-1)b_{j-1} - θ_jR + c|y|²a_{j-2} - Σ_{2<=i<=j-2}θ_ia_{j-i} + Re G_j`,
- (3b) `L_-b_j = -(j-1)a_{j-1} - Σ_{2<=i<=j-2}θ_ib_{j-i} + c|y|²b_{j-2} + Im G_j`.

(3b) for j=2 gives b_2=0. Suppose (3a),(3b) are solved for indices <j, and (3b) at j is solvable, i.e. its right side is ⟂R. Solve it with b_j⟂R. Solve (3a): a_j=α_j-θ_jL_+^{-1}R, with α_j not depending on θ_j. In (3b) at j+1, all terms except -ja_j are already known (indices <=j-1). As <L_+^{-1}R,R>≠0, exactly one θ_j makes that right side ⟂R. This closes the induction, by Lemma 2.

*Error.* E is a finite sum of terms s^{-j}𝒴 with j>=J+1, plus f(A)-T, T being the part of order <=J in s^{-1} of the Taylor expansion of R^pg(ζ). We have |ζ|+|∇ζ|<=Cs^{-2}(1+|y|)^m (m>=1). If (1+|y|)^m<=s, then |ζ|<=C/s<=1/2, and Taylor's formula at degree J+1 bounds f(A)-T and its gradient by Cs^{-J-1}(1+|y|)^{m'}R^p. If (1+|y|)^m>s, the four quantities |f(A)|<=|A|^p, |∇f(A)|<=C|A|^{p-1}|∇A|, |T|, |∇T| are <=C(1+|y|)^{m'}R<=C(1+|y|)^{m'}R^{1/2}·R^{1/2}, and there R^{1/2}<=C_Js^{-J-1}. (ΔA has cancelled, so only first derivatives of a_j,b_j enter ∇E.) ∎

Consequences, for s>=s_J. C_J denotes constants depending on J; **C denotes constants depending only on N,p,ω,β**.

- (4) A(s)→R with all weights: `||(1+|y|)^3(A-R)||_{H¹∩L^∞}<=C_Js^{-2}`; `|A_s|+|∇A_s|<=C_Js^{-3}(1+|y|)^mR`; `|ν'|<=C_Js^{-3}`.
- (5) Put K=J+1. `||(1+|y|²)E||_{H¹}` and `|(1+|y|)^2E|_∞` are <=C_Js^{-K}.

Let `S_s(w)=½||∇w||²+(ν/2)||w||²-||w||_{p+1}^{p+1}/(p+1)-(q/2)||yw||²`, so `S'(w)=-Δw+νw-f(w)-q|y|²w` and (3) reads

(6) `iA_s=S'(A)+E`.

S is gauge invariant, so <S'(w),iw>=0. Hence `<A,A_s>=<A,-iE>=O(C_Js^{-K})` and

(7) `| ||A(s)||²-||A(s')||² |<=C_Js^{1-K}` for s'>=s.

## 3. Decomposition

Let `φ(s)=ωs-Σ_{j=2}^Jθ_js^{1-j}/(j-1)`, so φ'=ν. Let Z_n be the solution of (1) with `Z_n(s_n)=e^{iφ(s_n)}A(s_n)`, s_n→∞. It is radial and in Σ. Drop n. As long as Z is L²-close to the orbit {e^{iγ}A(s)}, let γ(s) be the argument of ∫e^{-iφ}Z\bar A, and write

(8) `Z=e^{i(φ+γ)}w`, `w=A+δ`, so that `<δ,iA>=0`, `<w,A>>0`, γ(s_n)=0, δ(s_n)=0.

γ is C¹ since Z∈C(Σ)∩C¹(Σ*) and A∈C¹(Σ). From (1), `iw_s=S'(w)+γ'w`; subtracting (6),

(9) `iδ_s=S'(w)-S'(A)-E+γ'w`.

Put d=||δ||_{H¹} and m=||yδ||_{L²}; assume d<=1 and <w,A> >= ||R||²/2.

**(i) Phase.** Differentiating <w,iA>=0 with (6) and the equation of w:
`γ'<w,A> = <S'(A),δ> - <S'(w)-S'(A),A> + <E,w>`. Moving derivatives and weights onto A, and using |f(w)-f(A)|<=C(|A|^{p-1}+|δ|^{p-1})|δ|,

(10) `|γ'|<=Cd+C_Js^{-K}+C_Js^{-3}d`.

**(ii) Weighted norm.** By (9), `½(m²)'=<|y|²δ,δ_s>`. The Laplacian contributes at most 2m||∇δ||; νδ and q|y|²δ contribute 0; E contributes <=C_Js^{-K}m; γ'w contributes `|γ'<|y|²δ,iA>|<=C|γ'|m`. For the nonlinear term, `f(w)-f(A)=|w|^{p-1}δ+(|w|^{p-1}-|A|^{p-1})A`; the first part contributes 0, and
`||w|^{p-1}-|A|^{p-1}||A|<=C|A|^{p-1}|δ| + C·1_{p>2}|A||δ|^{p-1}`
(if |δ|<=|A|/2: mean value. If |δ|>|A|/2 and p<=2: the left side is <=|A||δ|^{p-1}<=C|A|^{p-1}|δ|.) As (1+|y|)(|A|+|A|^{p-1}) is bounded, this contributes <=Cm(d+||δ||_{2(p-1)}^{p-1}1_{p>2}) <=Cmd: for p>2 we have N<=3 and 2<=2(p-1)<8/N, an exponent allowed in H¹⊂L^r, and d^{p-1}<=d. Therefore, with C_1 independent of J,

(11) `|(m²)'|<=2m(C_1d+C_Js^{-K})` for s>=s_J.

(m itself need not be differentiable where it vanishes. Integrate (11) for `√(m²+ε²)`, whose derivative is bounded by C_1d+C_Js^{-K}, and let ε→0; this gives the integrated bound on m used in Section 5. The formula for (m²)' is obtained by the usual regularisation of the weight, as in (F2).)

**(iii) Mass.** ||w(s)||=||A(s_n)||, so 2<A,δ>=||A(s_n)||²-||A(s)||²-||δ||². With (4),(7),(8):

(12) `|<δ,R>|<=d²+C_Js^{1-K}+C_Js^{-2}d`, `|<δ,iR>|<=C_Js^{-2}d`.

## 4. The functional

`𝓕(s)=S_s(A+δ)-S_s(A)-<S_s'(A),δ>`, 𝓕(s_n)=0.

**Lemma 4 (exact identity).** With `𝒩=S'(w)-S'(A)-S''(A)δ=-(f(A+δ)-f(A)-f'(A)δ)`,

(13) `𝓕' = (ν'/2)||δ||² - (q'/2)||yδ||² + <𝒩,A_s> - <E,i(S'(w)-S'(A))> + γ'(<A_s,w>-<E,iw>)`.

*Proof.* By gauge invariance, S_s(w)=S_s(Z), so by (F2) its derivative is (ν'/2)||w||²-(q'/2)||yw||²; no regularity beyond Σ is used. Next, S'(A)=iA_s-E is continuous in s with values in Σ and C¹ with values in Σ*, while δ is C(Σ)∩C¹(Σ*), so <S'(A),δ> is C¹ with the expected derivative. The explicit s-derivatives add up to the first two terms of (13). The others are
`-<S'(A),A_s>-<S''(A)A_s,δ>-<S'(A),δ_s> = -<S''(A)δ,A_s>-<S'(A),w_s>`.
With w_s=-iS'(w)-iγ'w and S'(A)=iA_s-E, `-<S'(A),w_s>=<A_s,S'(w)>-<E,iS'(w)>+γ'<iA_s-E,iw>`. Also `<S'(A),A_s>=<S'(A),-i(S'(A)+E)>=<E,iS'(A)>`. Adding `0=-<S'(A),A_s>+<E,iS'(A)>` gives (13). ∎

**Signs.** q'=-2cs^{-3}<0, so the second term of (13) is >=0. It is the only term containing the uncontrolled weighted norm, and it has the favourable sign for integration backward from s_n.

**Bounds on the other terms**, for d<=1, s>=s_J:

- |ν'| ||δ||² <= C_Js^{-3}d².
- `|<𝒩,A_s>|<=C_J(s^{-3}d²+s^{-2K})`. If p>=2, |𝒩|<=C(|A|^{p-2}+|δ|^{p-2})|δ|² and A_s=O(s^{-3}) in L^∞; use H¹⊂L^p. If p<2: where (1+|y|)^m<=s we have |A|>=R/2, |𝒩|<=C|A|^{p-2}|δ|² (Taylor if |δ|<=|A|/2, size otherwise), and |A_s|R^{p-2}<=C_Js^{-3}(1+|y|)^mR^{p-1}<=C_Js^{-3}. Where (1+|y|)^m>s, use |𝒩|<=C|δ|^p and Young: |A_s||δ|^p<=C_Js^{-3}(|δ|²+((1+|y|)^mR)^{2/(2-p)}); the last function has integral O(s^{-2K}) over this region.
- `|<E,i(S'(w)-S'(A))>|<=C_Js^{-K}d`, by (5) (one derivative and the weight |y|² go to E; the term ∫|E||δ|^p is <=C_Js^{-K}d^p<=C_Js^{-K}d).
- `|γ'||<A_s,w>-<E,iw>| <= (Cd+C_Js^{-K})·C_J(s^{-K}+s^{-3}d)`, since <A_s,A>=O(s^{-K}).

Hence

(14) `𝓕'(s) >= -C_J(s^{-3}d²+s^{-K}d+s^{-2K})`, and so `𝓕(s)<=C_J∫_s^{s_n}(σ^{-3}d²+σ^{-K}d+σ^{-2K})dσ`.

**Coercivity.** `𝓕+(q/2)||yδ||² = ½||∇δ||²+(ν/2)||δ||²-∫[F(A+δ)-F(A)-f(A)·δ]`, F(z)=|z|^{p+1}/(p+1). By (F4) the integral is ½<f'(A)δ,δ>+O(d^{min(3,p+1)}), and f'(A)→f'(R) uniformly. So by (2) there are ε_0,C_2>0 **independent of J** such that, for d<=ε_0 and s>=s_J,

(15) `d² <= C_2(𝓕+(q/2)m²+<δ,R>²+<δ,iR>²)`.

## 5. Bootstrap, uniform in n

Fix an integer k>=2, **depending only on N,p,ω,β**, with `8C_2cC_1²/(k-1)² <= 1/4`, then K=k+2, J=K-1=k+1. This order is legitimate because C_1,C_2 do not depend on J.

**Claim.** There is s_*, independent of n, with `d_n(s)<=s^{-k}` on [s_*,s_n].

Let I be the maximal interval ending at s_n on which the decomposition exists and d<=s^{-k}. On I:

- (11) and m(s_n)=0: `m(s)<=∫_s^∞(C_1σ^{-k}+C_Jσ^{-k-2})dσ <= 2C_1s^{1-k}/(k-1)` for s>=s_*. Thus `(q/2)m² <= 2cC_1²s^{-2k}/(k-1)²`, and C_2 times this is <=s^{-2k}/16.
- (14): 𝓕(s)<=C_Js^{-2k-1}.
- (12): <δ,R>²+<δ,iR>²<=C_J(s^{-4k}+s^{-2k-2}+s^{-2k-4})<=C_Js^{-2k-2}.

By (15), d²<=s^{-2k}/16+C_Js^{-2k-1}<=¼s^{-2k} for s>=s_*, s_* large depending on J only. As d is continuous (and w stays close to A, so that the decomposition persists), I=[s_*,s_n]. ∎

By (10), also |γ_n(s)|<=C_J∫_s^∞(σ^{-k}+σ^{-K})dσ<=C_Js^{1-k}<=C_Js^{-1}.

## 6. Passage to the limit

At s=s_*, Z_n(s_*) is bounded in Σ (bounds on d,m), hence precompact in L². Along a subsequence Z_n(s_*)→Z_* in L², and Z_* is radial and in Σ. Let Z be the solution of (1) with Z(s_*)=Z_*, defined on [1/κ,∞), v the corresponding solution of the v-equation on [0,∞), and u=(1+t)^{-a}v∈C([0,∞);H¹), a solution of (1.1). By L² continuous dependence (F1), Z_n(s)→Z(s) in L² for every s>=s_*. Therefore, for s>=s_*,

`||Z(s)-e^{iφ(s)}R|| <= liminf_n ||Z_n(s)-e^{iφ(s)}R|| <= liminf_n(d_n+||A(s)-R||+|γ_n| ||R||) <= C_Js^{-1}`.

As φ(s)=ωs+O(s^{-1}) and s=τ+1/κ, `||Z(s)-e^{iω/κ}e^{iωτ}R||=O(s^{-1})`. Replace u by e^{-iω/κ}u. By the isometry v↔Z, `||v(t)-v_app(t)||_{L²}=O(s^{-1})=O((1+t)^{-(1-2β)})`. This proves the first part of Theorem 1.

*Non-scattering.* By Proposition 7.4 of the paper v_app is not asymptotically free (p<p_s(a) implies p<1+4/(N+2a)). If e^{-itΔ}v(t)→v_+ in L², then e^{-itΔ}v_app(t)→v_+, a contradiction. ∎

## 7. The sentence "Consequently ... sharp threshold"

For p_ns(a)<p<p_s(a), non-trivial scattering solutions exist by the reference [4] quoted in Remark 1.4(ii) of the paper ([4] = C. Bamri, S. Tayachi, Commun. Pure Appl. Anal. 22 (2023) 2365-2399; **used as a citation, not opened**), and Theorem 1 gives non-scattering ones. For p_s(a)<p<1+4/N, Theorem 1.3(ii) of the paper gives scattering of all H¹ solutions if N>=2. For N=1 the paper assumes in addition a(p-1)>1/2. That is automatic for p<=3 (p>p_s means a(p-1)>1-(p-1)/4), but not always for 3<p<5, when a<1/4. The assumption can be removed:

**Proposition 5.** N=1, 3<p<5, p>p_s(a): every H¹ solution scatters in H¹ (in the sense of Definition 1.1).

*Proof.* Put M=||v||_{L²}, X(T,t)=||v||_{L⁴(T,t;L^∞)}, ℓ=4/(5-p). As |||v|^{p-1}v||_{L¹}<=M²||v||_∞^{p-2} and 3/4=(5-p)/4+(p-2)/4, Hölder in time gives `||h|v|^{p-1}v||_{L^{4/3}(T,t;L¹)}<=M²||h||_{L^ℓ(T,∞)}X(T,t)^{p-2}`. Now ℓa(p-1)>1 iff a(p-1)>1-(p-1)/4 iff p>p_s(a), so ||h||_{L^ℓ(T,∞)}→0 as T→∞. Strichartz for the admissible pair (4,∞) gives X<=CM+CM²||h||_{L^ℓ(T,∞)}X^{p-2} with p-2>1. For T large, continuity in t (X(T,T)=0) gives X(T,∞)<=2CM. So the nonlinear term is in L^{4/3}(T,∞;L¹). For the derivative, `||h|v|^{p-1}v_x||_{L^{4/3}L¹}<=||h||_{L^ℓ}M||v_x||_{L^∞L²}X^{p-2}<∞`, v being bounded in H¹ (Theorem 1.3(i)). By the dual Strichartz estimate e^{-it∂_x²}v(t) is Cauchy in H¹. ∎

Hence, for 1<p<1+4/N, all H¹ solutions scatter if p>p_s(a), and some do not if p<p_s(a). The endpoint p=p_s(a) is not decided here, and the conjecture says nothing about it.

## 8. Numerical checks

`check.py` (same folder; N=1, Fourier discretisation, J=6; (p,β)=(3,.2),(3,.4),(1.6,.3),(2.5,.3)) tests, not proves:

- the recursion (3a),(3b): the solvability conditions hold (asserted), and ||E|| decays with measured slopes 7.0-7.2, as predicted (J+1=7), until rounding;
- `<L_+^{-1}R,R>=-½d||R_ω||²/dω`, and positivity of L_+ on R^⊥;
- identity (13): a finite-difference derivative of 𝓕 along the flow agrees with the right side within 3·10^{-10} absolute (values 7·10^{-7} to 1.5·10^{-5}), also for p=1.6;
- backward runs from s_n=20 and 40, started on A(s_n): from s_n=40 down to s=14 the L² distance to the orbit of A stays below 3·10^{-5} (β<=.3 or p=3, β=.2) and 7·10^{-4} (p=3, β=.4), and s²||w-R|| varies by at most 6%, as the term s^{-2}a_2 predicts. For p=3, β=.4 from s_n=20 the distance grows to 6·10^{-2} at s=7, where the asymptotic expansion is no longer accurate. Runs started on R(s_n) instead of A(s_n) keep an error of about the size of the initial one.

## 9. What remains uncertain

- The proof uses standard theorems without reproving them: well-posedness in L²/H¹/Σ, the Σ energy identity (F2), and uniqueness, decay, radial non-degeneracy and coercivity for the ground state.
- Section 7 depends on the paper's Theorem 1.3 and on its citation of [4].
- No independent mathematician has checked the argument. The conjecture is not formalised: in `draft.lean` the final theorem is a `sorry`. The file does contain, without `sorry`, (a) p<p_s(a) iff β<1/2, and (b) the bootstrap of Section 5 as a theorem about real functions (`bootstrap`): given (11), (12), (14), (15) at all times where d<=ε_0, it yields d<=s^{-k} on [s_*,s_n], with k chosen from c,C_1,C_2 before C_J, and s_* independent of n. The inequalities themselves, the existence of the decomposition, and all PDE facts are hypotheses or absent there.
- Prior art: web searches and the repository lookup found no earlier proof. Several services (Zenodo, Palomar, Semantic Scholar) were blocked, and most GitHub issue searches were rate limited, so these were not searched.

## References

1. M. Hamouda, M. Majdoub, arXiv:2611.14403. (Read: Sections 1, 2 in part, 7.)
2. T. Cazenave, *Semilinear Schrödinger Equations*, Courant Lecture Notes 10, 2003.
3. M. I. Weinstein, *Modulational stability of ground states of nonlinear Schrödinger equations*, SIAM J. Math. Anal. 16 (1985); *Lyapunov stability of ground states of nonlinear dispersive evolution equations*, Comm. Pure Appl. Math. 39 (1986).
4. M. K. Kwong, *Uniqueness of positive solutions of Δu-u+u^p=0 in R^n*, Arch. Rational Mech. Anal. 105 (1989).
5. Y. Tsutsumi, *L²-solutions for nonlinear Schrödinger equations and nonlinear groups*, Funkcial. Ekvac. 30 (1987).
6. Backward construction from approximate solutions: F. Merle, Comm. Math. Phys. 129 (1990); Y. Martel, F. Merle, *Multi solitary waves for nonlinear Schrödinger equations*, Ann. IHP Anal. Non Linéaire 23 (2006).

(References 2-6 are cited from memory as standard sources; they were not opened in this work.)
