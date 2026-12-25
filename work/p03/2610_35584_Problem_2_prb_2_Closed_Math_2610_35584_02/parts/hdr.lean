import Mathlib

namespace Swarm

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

section Core

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure]

def Rem (ψ : X → ℂ) (G : X → X →L[ℝ] ℂ) : Prop := ∀ h, ∀ᵐ x ∂μ, ‖ψ (x + h) - ψ x - G x h‖ₑ ≤
    ‖h‖ₑ * ∫⁻ s in Icc (0 : ℝ) 1, ‖G (x + s • h) - G x‖ₑ
