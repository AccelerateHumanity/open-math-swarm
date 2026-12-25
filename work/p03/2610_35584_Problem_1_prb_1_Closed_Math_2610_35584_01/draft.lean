import Mathlib

namespace Swarm

open MeasureTheory
open scoped ENNReal NNReal ContDiff

/-- Euclidean space `ℝ^d`. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- `g = (g_1, …, g_d)` is the weak gradient of `ψ : ℝ^d → ℂ`: both are locally integrable and
`∫ ψ ∂_i φ = - ∫ g_i φ` for all real test functions `φ ∈ C_c^∞(ℝ^d)`. -/
def IsWeakGrad {d : ℕ} (ψ : E d → ℂ) (g : Fin d → E d → ℂ) : Prop :=
  LocallyIntegrable ψ ∧ ∀ i, LocallyIntegrable (g i) ∧
    ∀ φ : E d → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, ((fderiv ℝ φ x (EuclideanSpace.single i 1) : ℝ) : ℂ) * ψ x
        = - ∫ x, ((φ x : ℝ) : ℂ) * g i x

/-- The Sobolev-Slobodeckij seminorm of order `σ ∈ (0,1)`, that is the `L^p(ℝ^d × ℝ^d)` norm of
`|f x - f y| / |x - y| ^ (d/p + σ)` (the Hölder seminorm for `p = ∞`, where `d/p = 0`);
by convention it is `0` for `σ = 0`. -/
noncomputable def slobodeckij {d : ℕ} (σ : ℝ) (p : ℝ≥0∞) (f : E d → ℂ) : ℝ≥0∞ :=
  if σ = 0 then 0 else
    eLpNorm (fun z : E d × E d => ‖f z.1 - f z.2‖ / ‖z.1 - z.2‖ ^ ((d : ℝ) / p.toReal + σ))
      p (volume.prod volume)

/-- The norm of `W^{m+σ,p}(ℝ^d; ℂ)`, `m ∈ ℕ`, `σ ∈ [0,1)`, with value `∞` if the function
is not in the space. The weak gradient is unique a.e.; the infimum over an empty set is `∞`. -/
noncomputable def sobolevNormAux {d : ℕ} (σ : ℝ) (p : ℝ≥0∞) : ℕ → (E d → ℂ) → ℝ≥0∞
  | 0, f => eLpNorm f p volume + slobodeckij σ p f
  | m + 1, f => eLpNorm f p volume +
      ⨅ (g : Fin d → E d → ℂ) (_ : IsWeakGrad f g), ∑ i, sobolevNormAux σ p m (g i)

/-- The norm of `W^{s,p}(ℝ^d; ℂ)` for real `s ≥ 0`. -/
noncomputable def sobolevNorm {d : ℕ} (s : ℝ) (p : ℝ≥0∞) (f : E d → ℂ) : ℝ≥0∞ :=
  sobolevNormAux (Int.fract s) p ⌊s⌋₊ f

/-- The phase-corrected gradient `conj ψ ∇ψ / |ψ|`, equal to `0` on `{ψ = 0}`, where
`g` is a weak gradient of `ψ`. -/
noncomputable def phaseGrad {d : ℕ} (ψ : E d → ℂ) (g : Fin d → E d → ℂ) (i : Fin d) :
    E d → ℂ :=
  fun x => if ψ x = 0 then 0 else (starRingEnd ℂ) (ψ x) * g i x / (‖ψ x‖ : ℂ)

/-- The phase-corrected gradient is bounded from `W^{s,p}(ℝ^d; ℂ)` into `W^{s-1,p}(ℝ^d; ℂ^d)`. -/
def PhaseGradBounded (d : ℕ) (s : ℝ) (p : ℝ≥0∞) : Prop :=
  ∃ C : ℝ≥0, ∀ (ψ : E d → ℂ) (g : Fin d → E d → ℂ), IsWeakGrad ψ g →
    sobolevNorm s p ψ < ⊤ →
      ∑ i, sobolevNorm (s - 1) p (phaseGrad ψ g i) ≤ C * sobolevNorm s p ψ

/-- Answer to Problem 1 of arXiv:2610.35584 (Hientzsch, Scandone, Wegner): for `d ≥ 1`, `s ≥ 1`
and `p ∈ [1,∞]` the phase-corrected gradient is bounded from `W^{s,p}` into `W^{s-1,p}` if and
only if `p < ∞` and `s < 1 + 1/p`, or `s = 1`. -/
def Statement : Prop :=
  ∀ (d : ℕ) (s : ℝ) (p : ℝ≥0∞), 1 ≤ d → 1 ≤ s → 1 ≤ p →
    (PhaseGradBounded d s p ↔ (p ≠ ⊤ ∧ s < 1 + 1 / p.toReal) ∨ s = 1)

theorem solution : Statement := by
  sorry

end Swarm
