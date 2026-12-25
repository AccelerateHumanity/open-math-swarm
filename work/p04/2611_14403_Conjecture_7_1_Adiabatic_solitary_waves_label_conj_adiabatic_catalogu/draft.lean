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

/-- `f` is radial (almost everywhere invariant under every linear isometry). -/
def IsRadial {N : ℕ} (f : L2 N) : Prop :=
  ∀ T : Sp N ≃ₗᵢ[ℝ] Sp N, ∀ᵐ x, f (T x) = f x

/-- Conjecture 7.1 of arXiv:2611.14403 (adiabatic solitary waves). Let `θ = 1`, `a > 0`, `N ≥ 1`,
`1 < p < p_s(a) = 1 + 4/(N+4a)`. For every `ω > 0` there is a solution `u` of (1.1), with radial data
if `N ≥ 2`, such that `v = e^A u` satisfies `inf_γ ‖v(t) - e^{iγ} v_app(t)‖_{L²} → 0`; in particular
`u` does not scatter in `L²`. Consequently, for `p_ns(a) = 1 + 2/(N+2a) < p < p_s(a)`, scattering and
non-scattering (non-trivial) solutions coexist, and `p_s(a)` is the threshold for scattering of all
solutions: for `p_s(a) < p < 1 + 4/N` every solution scatters. -/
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
        (∃ u : ℝ → L2 N, IsSolution a p u ∧ u 0 ≠ 0 ∧ ScattersL2 a u) ∧
        (∃ u : ℝ → L2 N, IsSolution a p u ∧ ¬ ScattersL2 a u))) ∧
    (1 + 4 / (N + 4 * a) < p → p < 1 + 4 / N →
      ∀ u : ℝ → L2 N, IsSolution a p u → ScattersL2 a u)

/-- Not formalised: the proof is in the accompanying write-up. It needs H¹ well-posedness of the
mass-subcritical NLS, Strichartz estimates, and existence, uniqueness, decay and coercivity of the
ground state, none of which is in Mathlib. -/
theorem solution : Statement := by
  sorry

end Swarm
