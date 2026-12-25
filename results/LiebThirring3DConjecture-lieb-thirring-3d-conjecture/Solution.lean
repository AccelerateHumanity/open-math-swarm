import FormalConjectures.Paper.LiebThirring3DConjecture

/-!
# `LiebThirring3DConjecture.lieb_thirring_3d_conjecture` is vacuously true as stated
-/

namespace Swarm

open MeasureTheory

theorem eq_zero_of_contDiff_top_of_hasCompactSupport
    (φ : EuclideanSpace ℝ (Fin 3) → ℂ) (h₁ : ContDiff ℝ ⊤ φ) (h₂ : HasCompactSupport φ) :
    φ = 0 := by
  have han : AnalyticOnNhd ℝ φ Set.univ := ContDiff.analyticOnNhd h₁
  haveI : NoncompactSpace (EuclideanSpace ℝ (Fin 3)) := RealNormedSpace.noncompactSpace _
  have hne : ¬ (∀ z, z ∈ tsupport φ) := by
    intro hall
    exact IsCompact.ne_univ (HasCompactSupport.isCompact h₂) (Set.eq_univ_of_forall hall)
  obtain ⟨z₀, hz₀⟩ := not_forall.mp hne
  have hev : φ =ᶠ[nhds z₀] 0 := notMem_tsupport_iff_eventuallyEq.mp hz₀
  have hz : AnalyticOnNhd ℝ (0 : EuclideanSpace ℝ (Fin 3) → ℂ) Set.univ :=
    fun _ _ => analyticAt_const
  exact AnalyticOnNhd.eq_of_eventuallyEq han hz hev

theorem solution : type_of% @LiebThirring3DConjecture.lieb_thirring_3d_conjecture := by
  intro N ψ hψ horth
  cases N with
  | zero => exact LiebThirring3DConjecture.lieb_thirring_3d_zero ψ
  | succ N =>
    exfalso
    have h0 : ∀ x, ψ 0 x = 0 := fun x =>
      congrFun (eq_zero_of_contDiff_top_of_hasCompactSupport (ψ 0) (hψ 0).1 (hψ 0).2) x
    have h : ∫ x, ψ 0 x * star (ψ 0 x) = if (0 : Fin (N + 1)) = 0 then (1 : ℂ) else 0 :=
      horth 0 0
    rw [if_pos rfl] at h
    have h' : ∫ x, ψ 0 x * star (ψ 0 x) = 0 := by
      have : (fun x => ψ 0 x * star (ψ 0 x)) = fun _ => 0 := by
        funext x
        rw [h0 x, zero_mul]
      rw [this, integral_zero]
    rw [h'] at h
    exact zero_ne_one h

end Swarm
