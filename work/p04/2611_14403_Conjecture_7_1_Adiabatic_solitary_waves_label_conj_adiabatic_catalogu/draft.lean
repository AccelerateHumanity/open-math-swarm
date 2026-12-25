import Mathlib

namespace Swarm

open MeasureTheory Filter Topology FourierTransform Laplacian SchwartzMap
open scoped ENNReal

/-- The space `ℝ^N`. -/
noncomputable abbrev Sp (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- The complex space `L²(ℝ^N)`. -/
noncomputable abbrev L2 (N : ℕ) := Lp (α := Sp N) ℂ 2 volume

/-- The `H¹` norm (up to equivalence), as an extended real: the `L²` norm of `(1+|ξ|) 𝓕f(ξ)`.
It is finite exactly when `f ∈ H¹`. -/
noncomputable def h1Norm {N : ℕ} (f : L2 N) : ℝ≥0∞ :=
  eLpNorm (fun ξ : Sp N => ((1 + ‖ξ‖ : ℝ) : ℂ) * (𝓕 f : L2 N) ξ) 2 volume

/-- `u ∈ C([0,∞); H¹)` solves `i u_t + Δu + i a (1+t)^{-1} u = -|u|^{p-1} u`, that is
`u_t = iΔu - a(1+t)^{-1}u + i|u|^{p-1}u`, tested against Schwartz functions and integrated in time.
This is equation (1.1) of the paper with `θ = 1`. -/
def IsSolution {N : ℕ} (a p : ℝ) (u : ℝ → L2 N) : Prop :=
  (∀ t, 0 ≤ t → h1Norm (u t) < ∞) ∧
  (∀ t₀, 0 ≤ t₀ → Tendsto (fun t => h1Norm (u t - u t₀)) (𝓝[Set.Ici 0] t₀) (𝓝 0)) ∧
  ∀ φ : 𝓢(Sp N, ℂ), ∀ t, 0 ≤ t →
    ∫ x, u t x * φ x = (∫ x, u 0 x * φ x) +
      ∫ s in (0 : ℝ)..t, ∫ x, (Complex.I * u s x * (Δ (φ : Sp N → ℂ)) x
        - ((a / (1 + s) : ℝ) : ℂ) * u s x * φ x
        + Complex.I * ((‖u s x‖ ^ (p - 1) : ℝ) : ℂ) * u s x * φ x)

/-- `R` is a positive radial solution of `-ΔR + ω R = R^p` in `H¹` (hence it is `R_ω`,
the unique one). -/
def IsGroundState {N : ℕ} (p ω : ℝ) (R : Sp N → ℝ) : Prop :=
  ContDiff ℝ 2 R ∧ (∀ x, 0 < R x) ∧ (∀ x y, ‖x‖ = ‖y‖ → R x = R y) ∧
  MemLp R 2 volume ∧ MemLp (fun x => fderiv ℝ R x) 2 volume ∧
  ∀ x, -(Δ R) x + ω * R x = R x ^ p

/-- `β = 2a(p-1)/(4-N(p-1))`. -/
noncomputable def beta (N : ℕ) (a p : ℝ) : ℝ := 2 * a * (p - 1) / (4 - N * (p - 1))

/-- `τ(t) = ((1+t)^{1-2β}-1)/(1-2β)`. -/
noncomputable def tau (β t : ℝ) : ℝ := ((1 + t) ^ (1 - 2 * β) - 1) / (1 - 2 * β)

/-- The modulated ground state
`v_app(t,x) = e^{iωτ(t)} (1+t)^{-Nβ/2} exp(iβ|x|²/(4(1+t))) R_ω(x/(1+t)^β)`. -/
noncomputable def vApp {N : ℕ} (β ω : ℝ) (R : Sp N → ℝ) (t : ℝ) (x : Sp N) : ℂ :=
  Complex.exp (Complex.I * ((ω * tau β t : ℝ) : ℂ)) * (((1 + t) ^ (-(N * β / 2)) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((β * ‖x‖ ^ 2 / (4 * (1 + t)) : ℝ) : ℂ)) *
    ((R (((1 + t) ^ β)⁻¹ • x) : ℝ) : ℂ)

/-- `v = e^A u` with `e^{A(t)} = (1+t)^a`. -/
noncomputable def renorm {N : ℕ} (a : ℝ) (u : ℝ → L2 N) (t : ℝ) : L2 N :=
  (((1 + t) ^ a : ℝ) : ℂ) • u t

/-- `u` scatters in `L²`: `‖e^{-itΔ} e^{A(t)} u(t) - u₊‖_{L²} → 0` for some `u₊ ∈ L²`; written on the
Fourier side, where `g = 𝓕 u₊` and `e^{itΔ}` is multiplication by `e^{-4π² i t |ξ|²}`. -/
def ScattersL2 {N : ℕ} (a : ℝ) (u : ℝ → L2 N) : Prop :=
  ∃ g : L2 N, Tendsto (fun t : ℝ => eLpNorm (fun ξ : Sp N =>
    (𝓕 (renorm a u t) : L2 N) ξ -
      Complex.exp (-(Complex.I * ((4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2 : ℝ) : ℂ))) * g ξ) 2 volume)
    atTop (𝓝 0)

/-- `u` scatters (in `H¹`, Definition 1.1 of the paper): as `ScattersL2`, with `u₊ ∈ H¹` and
convergence in `H¹`. -/
def ScattersH1 {N : ℕ} (a : ℝ) (u : ℝ → L2 N) : Prop :=
  ∃ g : L2 N, eLpNorm (fun ξ : Sp N => ((1 + ‖ξ‖ : ℝ) : ℂ) * g ξ) 2 volume < ∞ ∧
    Tendsto (fun t : ℝ => eLpNorm (fun ξ : Sp N => ((1 + ‖ξ‖ : ℝ) : ℂ) *
      ((𝓕 (renorm a u t) : L2 N) ξ -
        Complex.exp (-(Complex.I * ((4 * Real.pi ^ 2 * t * ‖ξ‖ ^ 2 : ℝ) : ℂ))) * g ξ)) 2 volume)
      atTop (𝓝 0)

/-- `f` is radial (almost everywhere invariant under every linear isometry). -/
def IsRadial {N : ℕ} (f : L2 N) : Prop :=
  ∀ T : Sp N ≃ₗᵢ[ℝ] Sp N, ∀ᵐ x, f (T x) = f x

/-- Conjecture 7.1 of arXiv:2611.14403 (adiabatic solitary waves). Let `θ = 1`, `a > 0`, `N ≥ 1`,
`1 < p < p_s(a) = 1 + 4/(N+4a)`. For every `ω > 0` there is a solution `u` of (1.1), with radial data
if `N ≥ 2`, such that `v = e^A u` satisfies `inf_γ ‖v(t) - e^{iγ} v_app(t)‖_{L²} → 0`; in particular
`u` does not scatter in `L²`. Consequently, for `p_ns(a) = 1 + 2/(N+2a) < p < p_s(a)`, scattering and
non-scattering (non-trivial) solutions coexist, and `p_s(a)` is the threshold for scattering of all
solutions: for `p_s(a) < p < 1 + 4/N` every solution scatters. Positive scattering
statements are in `H¹` (Definition 1.1); the non-scattering ones are in `L²`, which is stronger. -/
def Statement : Prop :=
  ∀ (N : ℕ) (a p : ℝ), 1 ≤ N → 0 < a → 1 < p →
    (p < 1 + 4 / (N + 4 * a) →
      (∀ (ω : ℝ) (R : Sp N → ℝ), 0 < ω → IsGroundState p ω R →
        ∃ u : ℝ → L2 N, IsSolution a p u ∧ (2 ≤ N → IsRadial (u 0)) ∧
          Tendsto (fun t : ℝ => ⨅ γ : ℝ, eLpNorm (fun x : Sp N =>
            renorm a u t x - Complex.exp (Complex.I * (γ : ℂ)) * vApp (beta N a p) ω R t x) 2 volume)
            atTop (𝓝 0) ∧
          ¬ ScattersL2 a u) ∧
      (1 + 2 / (N + 2 * a) < p →
        (∃ u : ℝ → L2 N, IsSolution a p u ∧ u 0 ≠ 0 ∧ ScattersH1 a u) ∧
        (∃ u : ℝ → L2 N, IsSolution a p u ∧ ¬ ScattersL2 a u))) ∧
    (1 + 4 / (N + 4 * a) < p → p < 1 + 4 / N →
      ∀ u : ℝ → L2 N, IsSolution a p u → ScattersH1 a u)

/-- `p < p_s(a)` is equivalent to `β < 1/2` (in the mass-subcritical range). -/
theorem lt_ps_iff_beta {N : ℕ} {a p : ℝ} (hN : 1 ≤ N) (ha : 0 < a) (hp : p < 1 + 4 / N) :
    p < 1 + 4 / (N + 4 * a) ↔ beta N a p < 1 / 2 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1 : (p - 1) * N < 4 := by
    have : p - 1 < 4 / N := by linarith
    rwa [lt_div_iff₀ hN'] at this
  have h2 : (0 : ℝ) < 4 - N * (p - 1) := by nlinarith
  have h3 : (0 : ℝ) < N + 4 * a := by positivity
  rw [beta, div_lt_iff₀ h2, ← sub_lt_iff_lt_add', lt_div_iff₀ h3]
  constructor <;> intro h <;> nlinarith

/-- Backward comparison: if `G' ≥ -g`, `P' = -g` on `[b,S]` and `G S ≤ P S`, then `G b ≤ P b`. -/
theorem backward_comparison {G G' P g : ℝ → ℝ} {b S : ℝ} (hbS : b ≤ S)
    (hG : ∀ x ∈ Set.Icc b S, HasDerivAt G (G' x) x)
    (hP : ∀ x ∈ Set.Icc b S, HasDerivAt P (-g x) x)
    (hle : ∀ x ∈ Set.Icc b S, -g x ≤ G' x) (hS : G S ≤ P S) : G b ≤ P b := by
  have hd : ∀ x ∈ Set.Icc b S, HasDerivAt (fun y => G y - P y) (G' x - -g x) x :=
    fun x hx => (hG x hx).sub (hP x hx)
  have hm : MonotoneOn (fun y => G y - P y) (Set.Icc b S) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc b S)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [(hd x (interior_subset hx)).deriv]
    linarith [hle x (interior_subset hx)]
  have := hm (Set.left_mem_Icc.2 hbS) (Set.right_mem_Icc.2 hbS) hbS
  simp only at this
  linarith

theorem hasDerivAt_inv_pow {x : ℝ} (hx : 0 < x) (j : ℕ) :
    HasDerivAt (fun y : ℝ => (y⁻¹) ^ (j + 1)) (-((j + 1 : ℝ) * (x⁻¹) ^ (j + 2))) x := by
  have h := (hasDerivAt_inv hx.ne').fun_pow (j + 1)
  convert h using 1
  rw [Nat.add_sub_cancel, ← inv_pow]
  push_cast
  ring

/-- Weighted norm: from `n = m²`, `|n'| ≤ 2 m (C₁ d + C_J s^{-k-2})` and `d ≤ s^{-k}`, `n(S) = 0`, one
gets `m(b) ≤ C₁ b^{1-k}/(k-1) + C_J b^{-k-1}/(k+1)` (here `k = l + 2`). Working with
`√(n+ε²)` avoids differentiating `m` where it vanishes. -/
theorem weighted_bound {C₁ CJ b S : ℝ} {l : ℕ} (hC₁ : 0 ≤ C₁) (hCJ : 0 ≤ CJ) (hb : 0 < b)
    (hbS : b ≤ S) {d n n' : ℝ → ℝ} (hn : ∀ x ∈ Set.Icc b S, HasDerivAt n (n' x) x)
    (hn0 : ∀ x ∈ Set.Icc b S, 0 ≤ n x) (hnS : n S = 0)
    (hd : ∀ x ∈ Set.Icc b S, d x ≤ (x⁻¹) ^ (l + 2))
    (hn' : ∀ x ∈ Set.Icc b S, |n' x| ≤ 2 * √(n x) * (C₁ * d x + CJ * (x⁻¹) ^ (l + 4))) :
    √(n b) ≤ C₁ * (b⁻¹) ^ (l + 1) / (l + 1) + CJ * (b⁻¹) ^ (l + 3) / (l + 3) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have key := backward_comparison (G := fun x => √(n x + ε ^ 2))
    (G' := fun x => n' x / (2 * √(n x + ε ^ 2)))
    (P := fun x => C₁ * (x⁻¹) ^ (l + 1) / (l + 1) + CJ * (x⁻¹) ^ (l + 3) / (l + 3) + ε)
    (g := fun x => C₁ * (x⁻¹) ^ (l + 2) + CJ * (x⁻¹) ^ (l + 4)) hbS ?_ ?_ ?_ ?_
  · refine le_trans (Real.sqrt_le_sqrt ?_) key
    nlinarith [sq_nonneg ε]
  · intro x hx
    have := hn0 x hx
    exact ((hn x hx).add_const _).sqrt (by positivity)
  · intro x hx
    have hx0 : 0 < x := hb.trans_le hx.1
    have h1 := ((hasDerivAt_inv_pow hx0 l).const_mul C₁).div_const ((l : ℝ) + 1)
    have h2 := ((hasDerivAt_inv_pow hx0 (l + 2)).const_mul CJ).div_const ((l : ℝ) + 3)
    convert (h1.add h2).add_const ε using 1
    push_cast
    have : (l : ℝ) + 1 ≠ 0 := by positivity
    have : (l : ℝ) + 3 ≠ 0 := by positivity
    have : (l : ℝ) + 2 + 1 = l + 3 := by ring
    rw [this]
    field_simp
    ring
  · intro x hx
    have hx0 : 0 < x := hb.trans_le hx.1
    have h0 := hn0 x hx
    have hr : 0 < √(n x + ε ^ 2) := Real.sqrt_pos.2 (by positivity)
    have hle : √(n x) ≤ √(n x + ε ^ 2) := Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε])
    have hB : C₁ * d x + CJ * (x⁻¹) ^ (l + 4) ≤ C₁ * (x⁻¹) ^ (l + 2) + CJ * (x⁻¹) ^ (l + 4) := by
      have := mul_le_mul_of_nonneg_left (hd x hx) hC₁
      linarith
    have hB0 : 0 ≤ C₁ * (x⁻¹) ^ (l + 2) + CJ * (x⁻¹) ^ (l + 4) := by positivity
    show -(C₁ * (x⁻¹) ^ (l + 2) + CJ * (x⁻¹) ^ (l + 4)) ≤ _
    rw [le_div_iff₀ (by positivity)]
    have h3 := (abs_le.1 (hn' x hx)).1
    have h4 : 2 * √(n x) * (C₁ * d x + CJ * (x⁻¹) ^ (l + 4)) ≤
        2 * √(n x) * (C₁ * (x⁻¹) ^ (l + 2) + CJ * (x⁻¹) ^ (l + 4)) :=
      mul_le_mul_of_nonneg_left hB (by positivity)
    have h5 : 2 * √(n x) * (C₁ * (x⁻¹) ^ (l + 2) + CJ * (x⁻¹) ^ (l + 4)) ≤
        2 * √(n x + ε ^ 2) * (C₁ * (x⁻¹) ^ (l + 2) + CJ * (x⁻¹) ^ (l + 4)) :=
      mul_le_mul_of_nonneg_right (by linarith) hB0
    nlinarith
  · have hS0 : 0 < S := hb.trans_le hbS
    simp only [hnS, zero_add, Real.sqrt_sq hε.le]
    have : 0 ≤ C₁ * (S⁻¹) ^ (l + 1) / (l + 1) + CJ * (S⁻¹) ^ (l + 3) / (l + 3) := by positivity
    linarith

/-- The functional: if `F' ≥ -C_J (s^{-3} d² + s^{-K} d + s^{-2K})`, `K = k+2`, `F(S)=0` and
`0 ≤ d ≤ s^{-k}` then `F(b) ≤ 3 C_J b^{-2k-1}` (here `k = l+2`). -/
theorem functional_bound {CJ b S : ℝ} {l : ℕ} (hCJ : 0 ≤ CJ) (hb : 1 ≤ b) (hbS : b ≤ S)
    {d F F' : ℝ → ℝ} (hF : ∀ x ∈ Set.Icc b S, HasDerivAt F (F' x) x) (hFS : F S = 0)
    (hd0 : ∀ x ∈ Set.Icc b S, 0 ≤ d x) (hd : ∀ x ∈ Set.Icc b S, d x ≤ (x⁻¹) ^ (l + 2))
    (hF' : ∀ x ∈ Set.Icc b S, -(CJ * ((x⁻¹) ^ 3 * d x ^ 2 + (x⁻¹) ^ (l + 4) * d x
      + (x⁻¹) ^ (2 * (l + 4)))) ≤ F' x) :
    F b ≤ 3 * CJ * (b⁻¹) ^ (2 * l + 5) := by
  have hb0 : 0 < b := by linarith
  have key := backward_comparison (G := F) (G' := F')
    (P := fun x => 3 * CJ * (x⁻¹) ^ (2 * l + 4 + 1) / (2 * l + 5))
    (g := fun x => 3 * CJ * (x⁻¹) ^ (2 * l + 6)) hbS hF ?_ ?_ ?_
  · refine key.trans ?_
    apply div_le_self (by positivity)
    have : (0 : ℝ) ≤ l := by positivity
    linarith
  · intro x hx
    have hx0 : 0 < x := hb0.trans_le hx.1
    have h1 := ((hasDerivAt_inv_pow hx0 (2 * l + 4)).const_mul (3 * CJ)).div_const (2 * (l : ℝ) + 5)
    convert h1 using 1
    push_cast
    have : (2 * (l : ℝ) + 4 + 1) = 2 * l + 5 := by ring
    rw [this]
    have : (2 * (l : ℝ) + 5) ≠ 0 := by positivity
    field_simp
  · intro x hx
    have hx0 : 0 < x := hb0.trans_le hx.1
    have ht0 : 0 ≤ x⁻¹ := by positivity
    have ht1 : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hb.trans hx.1)
    refine le_trans ?_ (hF' x hx)
    have e1 : (x⁻¹) ^ 3 * d x ^ 2 ≤ (x⁻¹) ^ (2 * l + 6) := by
      calc (x⁻¹) ^ 3 * d x ^ 2 ≤ (x⁻¹) ^ 3 * ((x⁻¹) ^ (l + 2)) ^ 2 := by
            gcongr
            · exact hd0 x hx
            · exact hd x hx
        _ = (x⁻¹) ^ (2 * l + 7) := by ring
        _ ≤ _ := pow_le_pow_of_le_one ht0 ht1 (by omega)
    have e2 : (x⁻¹) ^ (l + 4) * d x ≤ (x⁻¹) ^ (2 * l + 6) := by
      calc (x⁻¹) ^ (l + 4) * d x ≤ (x⁻¹) ^ (l + 4) * (x⁻¹) ^ (l + 2) := by
            gcongr
            exact hd x hx
        _ = _ := by ring
    have e3 : (x⁻¹) ^ (2 * (l + 4)) ≤ (x⁻¹) ^ (2 * l + 6) :=
      pow_le_pow_of_le_one ht0 ht1 (by omega)
    have := mul_le_mul_of_nonneg_left (add_le_add (add_le_add e1 e2) e3) hCJ
    show -(3 * CJ * (x⁻¹) ^ (2 * l + 6)) ≤ _
    linarith
  · rw [hFS]
    have hS0 : 0 < S := hb0.trans_le hbS
    positivity

/-- One improvement step of the bootstrap at the point `b`: `d ≤ s^{-k}` on `[b,S]` implies
`d(b)² ≤ b^{-2k}/4`, provided `k` is large depending on `c, C₁, C₂` only and `b` is large. -/
theorem bootstrap_step {c C₁ C₂ CJ b S : ℝ} {l : ℕ} (hc : 0 ≤ c) (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂)
    (hCJ : 0 ≤ CJ) (hl : 32 * C₂ * c * C₁ ^ 2 ≤ ((l : ℝ) + 1) ^ 2) (hb : 1 ≤ b) (hbS : b ≤ S)
    (hb1 : CJ / C₁ ≤ b) (hb2 : 16 * (C₂ * (3 * CJ + 2 * (1 + 2 * CJ) ^ 2)) ≤ b)
    {d n n' F F' r i : ℝ → ℝ} (hn : ∀ x ∈ Set.Icc b S, HasDerivAt n (n' x) x)
    (hF : ∀ x ∈ Set.Icc b S, HasDerivAt F (F' x) x)
    (hn0 : ∀ x ∈ Set.Icc b S, 0 ≤ n x) (hd0 : ∀ x ∈ Set.Icc b S, 0 ≤ d x)
    (hnS : n S = 0) (hFS : F S = 0) (hd : ∀ x ∈ Set.Icc b S, d x ≤ (x⁻¹) ^ (l + 2))
    (hn' : ∀ x ∈ Set.Icc b S, |n' x| ≤ 2 * √(n x) * (C₁ * d x + CJ * (x⁻¹) ^ (l + 4)))
    (hF' : ∀ x ∈ Set.Icc b S, -(CJ * ((x⁻¹) ^ 3 * d x ^ 2 + (x⁻¹) ^ (l + 4) * d x
      + (x⁻¹) ^ (2 * (l + 4)))) ≤ F' x)
    (hr : |r b| ≤ d b ^ 2 + CJ * (b⁻¹) ^ (l + 3) + CJ * (b⁻¹) ^ 2 * d b)
    (hi : |i b| ≤ CJ * (b⁻¹) ^ 2 * d b)
    (hco : d b ^ 2 ≤ C₂ * (F b + c * (b⁻¹) ^ 2 / 2 * n b + r b ^ 2 + i b ^ 2)) :
    d b ^ 2 ≤ ((b⁻¹) ^ (l + 2)) ^ 2 / 4 := by
  have hb0 : 0 < b := by linarith
  have hbm : b ∈ Set.Icc b S := Set.left_mem_Icc.2 hbS
  have hm := weighted_bound hC₁.le hCJ hb0 hbS hn hn0 hnS hd hn'
  have hFb := functional_bound hCJ hb hbS hF hFS hd0 hd hF'
  have hdb := hd b hbm
  have hdb0 := hd0 b hbm
  have hsq := Real.sq_sqrt (hn0 b hbm)
  have hs0 := Real.sqrt_nonneg (n b)
  have ht0 : 0 < b⁻¹ := by positivity
  have ht1 : b⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hb
  have hq1 : CJ * b⁻¹ ≤ C₁ := by
    rw [div_le_iff₀ hC₁] at hb1
    rw [← div_eq_mul_inv, div_le_iff₀ hb0]; linarith
  have hq2 : 16 * (C₂ * (3 * CJ + 2 * (1 + 2 * CJ) ^ 2)) * b⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hb0]; linarith
  generalize b⁻¹ = t at *
  have hL : (0 : ℝ) < l + 1 := by positivity
  -- the weighted norm
  have hm2 : √(n b) ≤ 2 * C₁ * t ^ (l + 1) / (l + 1) := by
    refine hm.trans ?_
    have h1 : CJ * t ^ (l + 3) ≤ C₁ * t ^ (l + 1) := by
      calc CJ * t ^ (l + 3) = (CJ * t) * t * t ^ (l + 1) := by ring
        _ ≤ C₁ * 1 * t ^ (l + 1) := by gcongr
        _ = _ := by ring
    have h2 : CJ * t ^ (l + 3) / (l + 3) ≤ C₁ * t ^ (l + 1) / (l + 1) := by
      gcongr
      linarith
    have : 2 * C₁ * t ^ (l + 1) / (l + 1) = C₁ * t ^ (l + 1) / (l + 1) + C₁ * t ^ (l + 1) / (l + 1) := by
      ring
    linarith
  have hnb : n b ≤ (2 * C₁ * t ^ (l + 1) / (l + 1)) ^ 2 := by
    rw [← hsq]; gcongr
  have hw : C₂ * (c * t ^ 2 / 2 * n b) ≤ (t ^ (l + 2)) ^ 2 / 16 := by
    calc C₂ * (c * t ^ 2 / 2 * n b) ≤ C₂ * (c * t ^ 2 / 2 * (2 * C₁ * t ^ (l + 1) / (l + 1)) ^ 2) := by
          gcongr
      _ = (32 * C₂ * c * C₁ ^ 2) / ((l : ℝ) + 1) ^ 2 * ((t ^ (l + 2)) ^ 2 / 16) := by
          field_simp
          ring
      _ ≤ 1 * ((t ^ (l + 2)) ^ 2 / 16) := by
          gcongr
          rw [div_le_one (by positivity)]; exact hl
      _ = _ := one_mul _
  -- the mass and phase terms
  have hr1 : |r b| ≤ (1 + 2 * CJ) * t ^ (l + 3) := by
    have h1 : d b ^ 2 ≤ t ^ (l + 3) := by
      calc d b ^ 2 ≤ (t ^ (l + 2)) ^ 2 := by gcongr
        _ = t ^ (2 * l + 4) := by ring
        _ ≤ _ := pow_le_pow_of_le_one ht0.le ht1 (by omega)
    have h2 : CJ * t ^ 2 * d b ≤ CJ * t ^ (l + 3) := by
      calc CJ * t ^ 2 * d b ≤ CJ * t ^ 2 * t ^ (l + 2) := by gcongr
        _ = CJ * t ^ (l + 4) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht0.le ht1 (by omega)) hCJ
    linarith
  have hi1 : |i b| ≤ (1 + 2 * CJ) * t ^ (l + 3) := by
    have h2 : CJ * t ^ 2 * d b ≤ CJ * t ^ (l + 3) := by
      calc CJ * t ^ 2 * d b ≤ CJ * t ^ 2 * t ^ (l + 2) := by gcongr
        _ = CJ * t ^ (l + 4) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht0.le ht1 (by omega)) hCJ
    have : 0 ≤ (1 + CJ) * t ^ (l + 3) := by positivity
    linarith
  have hsum : r b ^ 2 + i b ^ 2 ≤ 2 * (1 + 2 * CJ) ^ 2 * t ^ (2 * l + 5) := by
    have h1 : r b ^ 2 ≤ ((1 + 2 * CJ) * t ^ (l + 3)) ^ 2 := by
      rw [← sq_abs]; gcongr
    have h2 : i b ^ 2 ≤ ((1 + 2 * CJ) * t ^ (l + 3)) ^ 2 := by
      rw [← sq_abs]; gcongr
    have h3 : ((1 + 2 * CJ) * t ^ (l + 3)) ^ 2 ≤ (1 + 2 * CJ) ^ 2 * t ^ (2 * l + 5) := by
      calc ((1 + 2 * CJ) * t ^ (l + 3)) ^ 2 = (1 + 2 * CJ) ^ 2 * t ^ (2 * l + 6) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one ht0.le ht1 (by omega)) (by positivity)
    linarith
  have hrest : C₂ * (F b + (r b ^ 2 + i b ^ 2)) ≤ (t ^ (l + 2)) ^ 2 / 16 := by
    calc C₂ * (F b + (r b ^ 2 + i b ^ 2))
        ≤ C₂ * (3 * CJ * t ^ (2 * l + 5) + 2 * (1 + 2 * CJ) ^ 2 * t ^ (2 * l + 5)) := by gcongr
      _ = (16 * (C₂ * (3 * CJ + 2 * (1 + 2 * CJ) ^ 2)) * t) * ((t ^ (l + 2)) ^ 2 / 16) := by ring
      _ ≤ 1 * ((t ^ (l + 2)) ^ 2 / 16) := by gcongr
      _ = _ := one_mul _
  have : 0 ≤ (t ^ (l + 2)) ^ 2 := by positivity
  linarith [hco]

/-- The bootstrap of the write-up (Section 5), as a statement about real functions.
`d = ‖δ‖_{H¹}`, `n = ‖yδ‖²`, `F` the functional, `r = ⟨δ,R⟩`, `i = ⟨δ,iR⟩`. The constants `c, C₁, C₂, ε₀`
do not depend on the order of the approximate solution; `k` is chosen from them alone; the
constants `C_J, s_J`, which do depend on the order, come afterwards; and `s_*` does not depend on the
final time `S` nor on the functions. Hypotheses (11), (14), (12), (15) are only assumed at times
where `d ≤ ε₀`. -/
theorem bootstrap {c C₁ C₂ ε₀ : ℝ} (hc : 0 ≤ c) (hC₁ : 0 < C₁) (hC₂ : 0 ≤ C₂) (hε₀ : 0 < ε₀) :
    ∃ k : ℕ, 2 ≤ k ∧ ∀ CJ sJ : ℝ, 0 ≤ CJ → ∃ sstar : ℝ, 1 ≤ sstar ∧ sJ ≤ sstar ∧
      ∀ (S : ℝ) (d n n' F F' r i : ℝ → ℝ), ContinuousOn d (Set.Icc sstar S) →
        (∀ x ∈ Set.Icc sstar S, HasDerivAt n (n' x) x) →
        (∀ x ∈ Set.Icc sstar S, HasDerivAt F (F' x) x) →
        (∀ x ∈ Set.Icc sstar S, 0 ≤ n x) → (∀ x ∈ Set.Icc sstar S, 0 ≤ d x) →
        d S = 0 → n S = 0 → F S = 0 →
        (∀ x ∈ Set.Icc sstar S, d x ≤ ε₀ →
          |n' x| ≤ 2 * √(n x) * (C₁ * d x + CJ * (x⁻¹) ^ (k + 2)) ∧
          -(CJ * ((x⁻¹) ^ 3 * d x ^ 2 + (x⁻¹) ^ (k + 2) * d x + (x⁻¹) ^ (2 * (k + 2)))) ≤ F' x ∧
          |r x| ≤ d x ^ 2 + CJ * (x⁻¹) ^ (k + 1) + CJ * (x⁻¹) ^ 2 * d x ∧
          |i x| ≤ CJ * (x⁻¹) ^ 2 * d x ∧
          d x ^ 2 ≤ C₂ * (F x + c * (x⁻¹) ^ 2 / 2 * n x + r x ^ 2 + i x ^ 2)) →
        ∀ x ∈ Set.Icc sstar S, d x ≤ (x⁻¹) ^ k := by
  obtain ⟨l, hl⟩ := exists_nat_ge (32 * C₂ * c * C₁ ^ 2)
  have hl' : 32 * C₂ * c * C₁ ^ 2 ≤ ((l : ℝ) + 1) ^ 2 := by
    have : (0 : ℝ) ≤ l := by positivity
    nlinarith
  refine ⟨l + 2, by omega, fun CJ sJ hCJ => ?_⟩
  set M := max (max 1 sJ) (max (max (CJ / C₁) (16 * (C₂ * (3 * CJ + 2 * (1 + 2 * CJ) ^ 2)))) ε₀⁻¹)
    with hM
  have m1 : 1 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  have m2 : sJ ≤ M := (le_max_right _ _).trans (le_max_left _ _)
  have m3 : CJ / C₁ ≤ M := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have m4 : 16 * (C₂ * (3 * CJ + 2 * (1 + 2 * CJ) ^ 2)) ≤ M :=
    (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
  have m5 : ε₀⁻¹ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨M, m1, m2, ?_⟩
  clear_value M
  intro S d n n' F F' r i hdc hn hF hn0 hd0 hdS hnS hFS hyp x₀ hx₀
  by_contra hbad
  push Not at hbad
  have hpos : ∀ x, M ≤ x → 0 < x := fun x hx => by linarith
  have hgc : ContinuousOn (fun x : ℝ => (x⁻¹) ^ (l + 2)) (Set.Icc M S) :=
    (continuousOn_id.inv₀ fun x (hx : x ∈ Set.Icc M S) => (hpos x hx.1).ne').pow _
  -- the last bad time
  let B := {x ∈ Set.Icc x₀ S | (x⁻¹) ^ (l + 2) ≤ d x}
  have hsub : Set.Icc x₀ S ⊆ Set.Icc M S := Set.Icc_subset_Icc_left hx₀.1
  have hBc : IsCompact B := by
    refine isCompact_Icc.of_isClosed_subset ?_ (Set.sep_subset _ _)
    exact isClosed_Icc.isClosed_le (hgc.mono hsub) (hdc.mono hsub)
  obtain ⟨b, hbB, hbmax⟩ := hBc.exists_isGreatest ⟨x₀, Set.left_mem_Icc.2 hx₀.2, hbad.le⟩
  have hbM : M ≤ b := hx₀.1.trans hbB.1.1
  have hbS : b ≤ S := hbB.1.2
  have hsub' : Set.Icc b S ⊆ Set.Icc M S := Set.Icc_subset_Icc_left hbM
  have hlt : b < S := by
    rcases hbS.lt_or_eq with h | h
    · exact h
    · have h1 := hbB.2
      rw [h, hdS] at h1
      have : 0 < (S⁻¹) ^ (l + 2) := by
        have := hpos S (hbM.trans hbS)
        positivity
      linarith
  have hafter : ∀ x ∈ Set.Ioc b S, d x ≤ (x⁻¹) ^ (l + 2) := by
    intro x hx
    by_contra h
    push Not at h
    have : x ≤ b := hbmax ⟨⟨hbB.1.1.trans hx.1.le, hx.2⟩, h.le⟩
    linarith [hx.1]
  have hall : ∀ x ∈ Set.Icc b S, d x ≤ (x⁻¹) ^ (l + 2) := by
    intro x hx
    have hcl : x ∈ closure (Set.Ioc b S) := by rw [closure_Ioc hlt.ne]; exact hx
    exact ContinuousWithinAt.closure_le hcl
      ((hdc x (hsub' hx)).mono (Set.Ioc_subset_Icc_self.trans hsub'))
      ((hgc x (hsub' hx)).mono (Set.Ioc_subset_Icc_self.trans hsub')) hafter
  have hsmall : ∀ x ∈ Set.Icc b S, d x ≤ ε₀ := by
    intro x hx
    have hxM := hbM.trans hx.1
    have hx0 := hpos x hxM
    have ht1 : x⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (m1.trans hxM)
    calc d x ≤ (x⁻¹) ^ (l + 2) := hall x hx
      _ ≤ (x⁻¹) ^ 1 := pow_le_pow_of_le_one (by positivity) ht1 (by omega)
      _ = x⁻¹ := pow_one _
      _ ≤ ε₀ := inv_le_of_inv_le₀ hε₀ (m5.trans hxM)
  have H := fun x hx => hyp x (hsub' hx) (hsmall x hx)
  have hbm : b ∈ Set.Icc b S := Set.left_mem_Icc.2 hbS
  have step := bootstrap_step (l := l) hc hC₁ hC₂ hCJ hl' (m1.trans hbM) hbS (m3.trans hbM)
    (m4.trans hbM) (fun x hx => hn x (hsub' hx)) (fun x hx => hF x (hsub' hx))
    (fun x hx => hn0 x (hsub' hx)) (fun x hx => hd0 x (hsub' hx)) hnS hFS hall
    (fun x hx => (H x hx).1) (fun x hx => (H x hx).2.1) (H b hbm).2.2.1 (H b hbm).2.2.2.1
    (H b hbm).2.2.2.2
  have h1 := hbB.2
  have h2 : 0 < (b⁻¹) ^ (l + 2) := by
    have := hpos b hbM
    positivity
  nlinarith

/-- Not proved here. Formalised above: the parameter equivalence and the bootstrap (Section 5 of the
write-up). Missing from Mathlib and not formalised: well-posedness of the mass-subcritical NLS, the
energy identity, Strichartz estimates, and existence, uniqueness, decay, non-degeneracy and coercivity
of the ground state. -/
theorem solution : Statement := by
  sorry

end Swarm
