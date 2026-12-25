module

public import Mathlib

/-!
# A restricted Besicovitch–Federer projection theorem for a circle of directions in R³

Let `γ(θ) = (cos 2πθ, sin 2πθ, 1)/√2` and `ρ_θ(x) = x · γ(θ)` for `x ∈ ℝ³`. Problem 5.6 of the survey
arXiv:2610.35502 asks: if `E ⊆ ℝ³` is compact and purely `1`-unrectifiable with `0 < ℋ¹(E) < ∞`, is
`ℋ¹(ρ_θ(E)) = 0` for `ℋ¹`-almost every `θ ∈ [0,1)`? The theorem below says yes.

As in the survey, a set is purely `1`-unrectifiable if it meets every (rotated) Lipschitz graph in a set
of `ℋ¹`-measure zero.
-/

@[expose] public section

namespace RestrictedProjections

open MeasureTheory Set Metric Filter Topology

open scoped ENNReal NNReal RealInnerProductSpace

/-- Euclidean three-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Pure `1`-unrectifiability of `E ⊆ ℝ³`: `E` meets every (rotated) graph of a Lipschitz function
over a line in a set of zero `ℋ¹`-measure. The graph over the line spanned by the unit vector `e`
is `{t e + F t : t ∈ ℝ}`, where `F` is Lipschitz with values in the plane orthogonal to `e`. -/
def PurelyUnrectifiable (E : Set E3) : Prop :=
  ∀ (e : E3), ‖e‖ = 1 → ∀ (F : ℝ → E3) (K : ℝ≥0), LipschitzWith K F → (∀ t, ⟪e, F t⟫ = 0) →
    μH[1] (E ∩ range fun t : ℝ => t • e + F t) = 0

/-- The curve `γ(θ) = (cos 2πθ, sin 2πθ, 1)/√2` on the unit sphere of `ℝ³`. -/
noncomputable def γ (θ : ℝ) : E3 :=
  (1 / √2) • !₂[Real.cos (2 * Real.pi * θ), Real.sin (2 * Real.pi * θ), 1]

/-- The projection `ρ_θ(x) = x · γ(θ)`. -/
noncomputable def ρ (θ : ℝ) (x : E3) : ℝ := ⟪x, γ θ⟫

/-- **A restricted Besicovitch–Federer projection theorem** (Problem 5.6 of arXiv:2610.35502, answered yes).
If `E ⊆ ℝ³` is compact and purely `1`-unrectifiable with `0 < ℋ¹(E) < ∞`, then `ℋ¹(ρ_θ(E)) = 0` for
`ℋ¹`-almost every `θ ∈ [0,1)`. -/
theorem ae_hausdorffMeasure_projection_eq_zero (E : Set E3) (hE : IsCompact E)
    (hU : PurelyUnrectifiable E) (hpos : 0 < μH[1] E) (hfin : μH[1] E < ∞) :
    ∀ᵐ θ ∂((μH[1] : Measure ℝ).restrict (Ico 0 1)), μH[1] (ρ θ '' E) = 0 := by
  sorry

end RestrictedProjections
