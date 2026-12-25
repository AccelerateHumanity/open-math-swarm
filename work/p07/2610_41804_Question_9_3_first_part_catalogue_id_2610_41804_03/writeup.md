# Geometric convergence of the inverse iteration for the critical curl quotient

**Source.** J. Mederski, *Critical curl extremals and the hyperbolic plane*, arXiv:2610.41804v1 (30 Oct 2026), Question 9.3, first part.

**Question.** In the setting of Theorem 1.1(c) let ψ ∈ D^{1,3/2}(H²) be nonzero, of one sign and radial about a point of H²; u_0 = A(ψ) = ρ^{-1}ψ e_θ, u_{n+1} = I(u_n), v_n = u_n/‖u_n‖_{L³}. Are there C > 0 and λ < 1 with

  ‖v_n − v_∞^{(n)}‖_{L³} ≤ Cλⁿ and Q(u_n) − S^T_{3/2,curl} ≤ Cλⁿ,

where v_∞^{(n)} is the limit of the even or of the odd iterates according to the parity of n?

**Verdict: yes** (claimed proof; not peer reviewed; only Steps 1–3 are formalized, see Section 6). The second part of Question 9.3 (basin of attraction of the two-cycle, for general u_0) is *not* treated.

**Theorem.** There is a universal number μ₂ ∈ [0,1), the second eigenvalue of the operator T below, such that for every κ ∈ (μ₂,1) and every start as above there is C with
‖v_n − v_∞^{(n)}‖_{L³} ≤ C κ^{n/2} and Q(u_n) − S^T_{3/2,curl} ≤ C κⁿ for all n ≥ 0.

Hence λ = κ^{1/2} answers the question. C depends on the start and on κ. Numerically (floating point, not proved) μ₂ ≈ 0.6700, which agrees with the factor "about 0.67 per step" the paper observes for the energy.

**What is used from the paper.** (P1) The existence of a positive radial minimizer ψ_* of Λ_{H²}, normalized by −Δ_{3/2}ψ_* = ψ_*². (P2) Theorem 1.1(c): convergence without rate. (P3) Lemma 6.1: Q(I(u)) ≤ Q(u), D(I(u)) = Γ(u), I(cu) = c|c| I(u). (P4) The formulas I²(A(ψ)) = A(Rψ), (4.2)–(4.4) and (7.3). The new point is the radial nondegeneracy of ψ_* (Step 3), proved without computer assistance.

## 0. Notation

The maps (1.5) are L³ isometries that commute with I and preserve Q, and I(−u) = −I(u). So we may take the centre O = (1,0) and ψ ≥ 0. Let X = L³((0,∞), sinh t dt) with norm ‖·‖. For f ∈ X put

J_f(t) = ∫_0^t f² sinh, (Rf)(t) = ∫_t^∞ J_f²/sinh², m(f) = ∫|f|³ sinh, E(f) = ∫_0^∞ J_f³/sinh² dt.

Hölder gives
(0.1) 0 ≤ J_f(t) ≤ ‖f‖² (cosh t − 1)^{1/3}, and, for f,g ∈ X, |∫_0^t fg sinh| ≤ ‖f‖‖g‖(cosh t − 1)^{1/3}.

Since (cosh t −1)^{2/3}/sinh² t is O(t^{-2/3}) at 0 and O(e^{-4t/3}) at ∞,
(0.2) |Rf(t)| ≤ C‖f‖⁴ e^{-4t/3}.
As e^{-4t} sinh t is integrable, R : X → X is a bounded homogeneous quartic polynomial map. As (cosh t −1)/sinh² t = 1/(cosh t+1) is integrable, E is a bounded homogeneous polynomial of degree 6 on X. Also m is C² on X, because s ↦ |s|³ is C² with second derivative 6|s|.

Write ψ = ψ_* and J = J_{ψ_*} from now on. Then Rψ = ψ, i.e. ψ' = −J²/sinh², ψ > 0 and J > 0 on (0,∞), and I_* := m(ψ) = E(ψ) (test the equation with ψ). By (0.2) ψ ≤ Ce^{-4t/3}, so ψ² sinh is integrable and J is bounded.

Let w = 2ψ sinh t and ⟨f,g⟩ = ∫ f g w dt. By Hölder X embeds continuously in L²(w), injectively as w > 0. Define

(Tη)(t) = ∫_t^∞ (2J/sinh²) j_η ds, j_η(s) = ∫_0^s η w.

This is DR(ψ). By (0.1), |j_η| ≤ 2‖ψ‖‖η‖(cosh −1)^{1/3} and, as for (0.2), |Tη| ≤ C‖η‖e^{-4t/3}.

* *T is compact on X.* For ‖η‖ ≤ 1 the functions Tη are bounded by Ce^{-4t/3} and have locally bounded derivatives on (0,∞); use Arzelà–Ascoli and dominated convergence.
* *T is symmetric and nonnegative.* Integrating by parts,
(0.3) ⟨Tη,ζ⟩ = ∫_0^∞ (2J/sinh²) j_η j_ζ dt.
The boundary terms (Tη) j_ζ vanish: at 0, Tη is bounded and j_ζ → 0; at ∞ the product is O(e^{-4t/3}e^{t/3}).
* *Tψ = 4ψ*, because j_ψ = 2J.

Let X_0 = {h ∈ X : ⟨h,ψ⟩ = 0} = {h : ∫ψ²h sinh = 0}, a closed subspace. T X_0 ⊂ X_0, since ⟨Th,ψ⟩ = 4⟨h,ψ⟩.

## 1. Minimality gives ⟨Th,h⟩ ≤ ⟨h,h⟩ on X_0

*Claim:* E(f) ≤ m(f)²/I_* for all f ∈ X, with equality at f = ψ.

Let f ≠ 0 and χ = Rf. Then χ ∈ X, and e(χ) := ∫|χ'|^{3/2} sinh = E(f) < ∞. So χ is a radial finite-energy function and minimality of ψ gives e(χ) ≥ I_*^{1/2} m(χ)^{1/2} (the value of e/m^{1/2} at ψ is I_*^{1/2}). Integrating by parts (J_f χ → 0 at both ends by (0.1), (0.2)),
E(f) = −∫J_f χ' = ∫ f² χ sinh ≤ m(f)^{2/3} m(χ)^{1/3} ≤ m(f)^{2/3} (E(f)²/I_*)^{1/3}.
Hence E(f)^{1/3} ≤ m(f)^{2/3} I_*^{-1/3}, which is the claim.

Let h ∈ X_0 and f = ψ + εh. Then J_f = J + εj + ε²k with j = j_h and k = ∫_0^t h² sinh. The ε-coefficient of m vanishes, so
m(f)²/I_* = I_* + 6ε² ∫ψh² sinh + o(ε²).
The ε-coefficient of E is 3∫J²j/sinh² = −3∫ψ'j = 3∫ψ j' = 6∫ψ²h sinh = 0. The ε²-coefficient is 3∫J²k/sinh² + 3∫J j²/sinh², and ∫J²k/sinh² = −∫ψ'k = ∫ψh² sinh. (The boundary terms ψj, ψk are O(e^{-4t/3}e^{t/3}) at ∞ and vanish at 0.) The claim therefore gives 3∫ψh² sinh + 3∫J j²/sinh² ≤ 6∫ψh² sinh, i.e. by (0.3)

(1.1) ⟨Th,h⟩ ≤ ⟨h,h⟩ for h ∈ X_0.

## 2. If Tη = η with 0 ≠ η ∈ X_0, then η has exactly one zero in (0,∞), and changes sign there

Such η satisfies the linear system
(2.1) η' = −(2J/sinh²) j, j' = 2ψ sinh·η, j(0+) = 0, η(∞) = 0,
with coefficients continuous on (0,∞). If η and j vanish at a common point, or η vanishes on an open interval, then η ≡ 0. So zeros of η in (0,∞) are simple. η has a zero, since ⟨η,ψ⟩ = 0 with ψ, w > 0.

Suppose η(a) = η(b) = 0 with 0 < a < b. Let η_1 = η·1_{(0,a)}, η_2 = η·1_{(a,b)}; both are nonzero. Choose (α,β) ≠ 0 with ζ = αη_1 + βη_2 ∈ X_0. Then ζ ≠ 0, ζ is locally Lipschitz on (0,∞), and |ζ| ≤ C|η| ≤ Ce^{-4t/3}. Put a[ζ] = ∫(sinh²/2J) ζ'² dt. Because η vanishes at a and b, integration by parts on each interval gives
∫_{I_i}(sinh²/2J)η'² = −∫_{I_i} jη' = ∫_{I_i} j'η = ∫_{I_i} η² w, so a[ζ] = ⟨ζ,ζ⟩.
Moreover ⟨ζ,ζ⟩ = ∫ j_ζ' ζ = −∫ j_ζ ζ' ≤ ⟨Tζ,ζ⟩^{1/2} a[ζ]^{1/2} by Cauchy–Schwarz and (0.3). Hence ⟨ζ,ζ⟩ ≤ ⟨Tζ,ζ⟩, and by (1.1) equality holds. So ζ is a zero of the nonnegative quadratic form ⟨h,h⟩ − ⟨Th,h⟩ on X_0, whence ⟨ζ − Tζ, h⟩ = 0 for all h ∈ X_0. As ζ − Tζ ∈ X_0, Tζ = ζ. Thus ζ solves (2.1) and vanishes on (b,∞), so ζ ≡ 0, a contradiction.

## 3. Nondegeneracy: T has no eigenvalue 1 on X_0

Use the variable of the paper, r = (e^{2t}−1)/2. Then dr/dt = 1+2r, sinh² t·(1+2r) = r², and with K(r) = (1+2r)^{-3/2} and ' = d/dr,

ψ' = −J²/r², J' = rKψ².

For a C¹ function f(r) put F[f] = −(r²/2J) f' and Lf = F[f]' − 2rKψ f. System (2.1) reads F[η] = j, Lη = 0.

**Identity.** For c ∈ R let W_c = rψ' + cψ. Then

(3.1) L W_c = rψ²K [ rK'/K − (3/2)(c−1) ].

*Proof.* F[ψ] = J/2, so Lψ = ½rKψ² − 2rKψ² = −(3/2) rKψ². Next rψ' = −J²/r has derivative J²/r² − 2JJ'/r, so F[rψ'] = −J/2 + rJ' and F[rψ']' = J'/2 + rJ''. Here J'' = Kψ² + rK'ψ² + 2rKψψ', so F[rψ']' = (3/2)rKψ² + r²K'ψ² + 2rKψ·(rψ'), i.e. L(rψ') = (3/2)rKψ² + r²K'ψ². Add cLψ. ∎

Also rK'/K = −3r/(1+2r), which is **strictly decreasing**.

Suppose Tη = η, 0 ≠ η ∈ X_0. By Step 2, η has exactly one zero r_0 and changes sign there. Choose c with (3/2)(c−1) = r_0K'(r_0)/K(r_0). By (3.1), L W_c is positive on (0,r_0) and negative on (r_0,∞), so η·L W_c has a strict constant sign off r_0 and ∫_0^∞ η L W_c dr ≠ 0. On the other hand η'F[W_c] = −(2J/r²)F[η]F[W_c] = W_c'F[η], so
∫ η L W_c dr = ∫ (η L W_c − W_c Lη) dr = [ η F[W_c] − W_c F[η] ]_0^∞.
The bracket vanishes at both ends:

* F[W_c] = (c−1)J/2 + r²Kψ² and F[η] = j. J is bounded, so ψ = ∫_r^∞ J²/r² ≤ C/r and W_c = −J²/r + cψ → 0 at ∞; also r²Kψ² → 0 there. Since |η| ≤ Ce^{-4t/3}, ∫|η|w dt < ∞, so j is bounded, and η → 0. So the bracket tends to 0 at ∞.
* At 0: J = O(r²) (because ψ is bounded), so W_c is bounded and F[W_c] → 0; η is bounded and j → 0.

(The integral converges absolutely: near 0 the integrand is O(r), and near ∞ it is O(r·r^{-2}·r^{-3/2}·|η|).) This is a contradiction. ∎

**Consequence.** Let μ₂ be the spectral radius of T on X_0. Since T|X_0 is compact, its nonzero spectrum (on the complexification) consists of eigenvalues that accumulate only at 0. By symmetry in L²(w) they are real, and real and imaginary parts of eigenvectors are eigenvectors or 0. By (0.3) they are ≥ 0, by (1.1) they are ≤ 1, and by Step 3 none equals 1. Therefore **μ₂ < 1**.

## 4. Geometric convergence

Fix κ ∈ (μ₂,1) and κ_0 ∈ (μ₂,κ). There is a norm |·| on X_0 equivalent to ‖·‖ with |Th| ≤ κ_0|h|.

**Even iterates.** Let u_{2k} = A(ψ_k), so ψ_{k+1} = Rψ_k, ψ_k ≥ 0, ψ_k ≠ 0. Let ℓ(f) = I_*^{-1}∫ψ²f sinh, a bounded functional on X with ℓ(ψ) = 1 and kernel X_0. Then ℓ(ψ_k) > 0; set f_k = ψ_k/ℓ(ψ_k). By homogeneity f_{k+1} = P(f_k) with P(f) = Rf/ℓ(Rf), and P(ψ) = ψ. By Theorem 1.1(c), f_k → ψ in X. P is smooth near ψ, and for h ∈ X_0, DP(ψ)h = Th − ℓ(Th)ψ = Th. With h_k = f_k − ψ ∈ X_0 we get |h_{k+1}| ≤ κ_0|h_k| + C|h_k|² ≤ κ|h_k| for large k. Thus

(4.1) ‖f_k − ψ‖ ≤ C κ^k for all k ≥ 0.

By (4.3) of the paper, ‖A(f)‖_{L³} = (4π²)^{1/3}‖f‖ for radial f. The map f ↦ f/‖f‖ is Lipschitz near ψ and v_{2k} = A(f_k)/‖A(f_k)‖. So ‖v_{2k} − A_*/‖A_*‖‖_{L³} ≤ Cκ^k.

**Odd iterates.** For 0 ≤ f ∈ X let U_f be the poloidal field D(A(Rf)). For f = f_k, v = I(A(f)) lies in M and I(v) = A(Rf), so v = Γ(v) = D(I(v)) = U_f by (P3). By (4.2), ∇×A(χ) is a fixed linear expression in ∇χ with length |∇_gχ|/ρ². For χ = Rf, χ' = −(J_f/sinh)² ≤ 0, so U_f = (J_f/sinh t) ρ^{-1} e, where e is a unit vector field that does not depend on f. Since dx = ρ³ dθ dV_g,

‖U_f − U_g‖³_{L³} = 4π² ∫_0^∞ |J_f − J_g|³/sinh² dt ≤ C ‖f−g‖³‖f+g‖³,

using |J_f − J_g| ≤ ‖f−g‖‖f+g‖(cosh−1)^{1/3}. Since I(cu) = c²I(u) for c > 0, v_{2k+1} = U_{f_k}/‖U_{f_k}‖. As U_ψ = U_* ≠ 0, ‖v_{2k+1} − U_*/‖U_*‖‖_{L³} ≤ C‖f_k − ψ‖ ≤ Cκ^k.

Both parities together: ‖v_n − v_∞^{(n)}‖_{L³} ≤ C κ^{n/2}.

**Energy.** By (7.3), Q(u_{2k+1}) = G(f_k) with G(f) = 2π m(f)/E(f)^{1/2}. G is C² near ψ. By the claim in Step 1, G ≥ 2πI_*^{1/2} = S^T_{3/2,curl} with equality at ψ, so DG(ψ) = 0 and G(f) − S^T ≤ C‖f−ψ‖² near ψ. By (4.1), Q(u_{2k+1}) − S^T ≤ Cκ^{2k}, for all k after enlarging C. By (P3), Q(u_{2k+2}) ≤ Q(u_{2k+1}). Hence Q(u_n) − S^T ≤ C κⁿ. ∎

## 5. Checks, limits, sources

* `check.py` (floating point; not part of the proof): ψ_*(0) = 2.188860, S^T = 11.2614706 (both as in the paper); eigenvalues of T 4.0000, 0.6700, 0.2634, 0.1396, ...; the integrated form of (3.1) holds to about 2·10⁻¹³ for four values of c; ratio in (1.1) below 0.6700 on 2000 random h ∈ X_0; iteration from A_T: the even and the odd errors both contract by 0.6700 per double step, the energy error by 0.4490 = 0.6700² per double step.
* The proof relies on Theorem 1.1(c) and the other cited statements of a recent preprint, which were read but not independently refereed. No independent expert has checked this write-up.
* Not covered: the basin of attraction for general u_0 (second part of Question 9.3), a proved numerical value of μ₂, and a proof that the rate is optimal.
* Prior art: the project's lookup (trackers, GitHub, local copy of recent arXiv papers) and web searches found no earlier answer. Zenodo, the Palomar registry and Semantic Scholar could not be opened. The comparison-function argument of Step 3 is a standard type of argument for uniqueness and nondegeneracy of radial solutions; only its use here is claimed as new, as far as we could search.
* `draft.lean` states the result in Lean; its proof is `sorry`. The full answer has not been verified by Lean; see Section 6 for the part that has.

## 6. What Lean has checked

`nondegenerate_partial.lean` compiles without `sorry` and uses only the axioms propext, Classical.choice and Quot.sound. It does not answer Question 9.3 and was not submitted as a solution. Its main theorem, `nondegenerate_of_minimizer`, is Steps 1–3 in the variable r (σ(r) = r(1+2r)^{-3/2}, so sinh t dt = σ dr and dt/sinh² t = dr/r²):

> Let ψ > 0 be continuous on (0,∞), O(1/(1+r)), with ψ' = −J_ψ²/r², and let ψ minimize ∫r|χ'|^{3/2}dr / (∫|χ|³σ)^{1/2} among nonnegative differentiable χ = O(1/(1+r)) of finite energy. If x is continuous, O(1/(1+r)), x' = −(2J_ψ/r²)∫_0^r 2ψxσ and ∫ψ²xσ = 0, then x = 0 on (0,∞).

The class O(1/(1+r)) loses nothing: ψ_* ≍ e^{-2t}, and an eigenfunction in X is bounded, so j is bounded and x' = O(r^{-2}). These two remarks and the passage from t to r are not in the Lean file.

The Lean proof differs from the text in two places. Step 2 evaluates ⟨Tζ,ζ⟩ − ⟨ζ,ζ⟩ exactly as d²∫_a^b 4J/r² + c²∫_b^∞ 4J/r², with d = (α−β)j(a), c = αj(a) + β(j(b)−j(a)) and j(r) = ∫_0^r ψησ; hence no equality case of a quadratic form is needed. Step 3 uses that ηF[W_c] − W_cF[η] is monotone with limit 0 at both ends, so no improper integral is needed.

Not formalized: Theorem 1.1 of the paper (symmetrization, existence and uniqueness of the profile on H², and convergence without rate), the L³ gauge theory and the curl reduction, the compactness of T, and Step 4.

**Reference.** J. Mederski, *Critical curl extremals and the hyperbolic plane*, arXiv:2610.41804v1. (It cites Dutta–Sandeep and Kawano–Yanagida–Yotsutani for existence, symmetry and uniqueness of ψ_*; those papers were not opened.)
