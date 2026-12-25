import Mathlib

namespace Swarm

open ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The compression `P_S A|_S : S → S` of a bounded operator `A` to a closed subspace `S`. -/
noncomputable def compression (A : H →L[ℂ] H) (S : Submodule ℂ H) [S.HasOrthogonalProjection] :
    S →L[ℂ] S :=
  S.orthogonalProjection ∘L A ∘L S.subtypeL

/-- Conjecture C of J.-C. Bourin, "A Journey into Matrix Analysis" (arXiv:2307.03064):
every bounded operator `A` on an infinite dimensional separable complex Hilbert space has a closed
subspace `S` such that the compressions of `A` to `S` and to `Sᗮ` are unitarily equivalent. -/
def Statement : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H], ¬ FiniteDimensional ℂ H →
    ∀ A : H →L[ℂ] H, ∃ (S : Submodule ℂ H) (_ : IsClosed (S : Set H))
      (_ : S.HasOrthogonalProjection) (V : S ≃ₗᵢ[ℂ] Sᗮ),
      ∀ x : S, V (compression A S x) = compression A Sᗮ (V x)

/-- Open: only partial results are known (see the write-up). -/
theorem solution : Statement := by
  sorry

end Swarm
