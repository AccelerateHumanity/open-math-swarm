import FormalConjectures.ErdosProblems.«1117»

namespace Swarm

open Filter

/-- The statement of Li's theorem `bounded_maxPoints_at_arbitrarily_large_radii`, taken here as a
hypothesis (not proved in this file), implies the negation of `erdos_1117.part.b`. -/
theorem bridge
    (li : ∀ f : ℂ → ℂ, Differentiable ℂ f → f ≠ 0 →
      (¬∃ (c : ℂ) (m : ℕ), c ≠ 0 ∧ ∀ z : ℂ, f z = c * z ^ m) →
      ∃ B : ℕ, ∀ R : ℝ, 0 < R → ∃ r : ℝ, R < r ∧
        ({z : ℂ | ‖z‖ = r ∧ ∀ w : ℂ, ‖w‖ = r → ‖f w‖ ≤ ‖f z‖}).Finite ∧
        ({z : ℂ | ‖z‖ = r ∧ ∀ w : ℂ, ‖w‖ = r → ‖f w‖ ≤ ‖f z‖}).ncard ≤ B) :
    ¬ (type_of% @Erdos1117.erdos_1117.part.b) := by
  rintro ⟨f, hf, hnm, ht⟩
  have hne : f ≠ 0 := by
    rintro rfl
    exact hnm ⟨0, 0, by simp⟩
  obtain ⟨B, hB⟩ := li f hf hne (fun ⟨c, m, _, h⟩ => hnm ⟨c, m, h⟩)
  obtain ⟨R, hR⟩ := eventually_atTop.1 (ht.eventually_ge_atTop (B + 1))
  obtain ⟨r, hr, -, hcard⟩ := hB (max R 1) (by positivity)
  have h1 := hR r ((le_max_left _ _).trans hr.le)
  have hset : {z : ℂ | ‖z‖ = r ∧ ‖f z‖ = sSup ((norm ∘ f) '' Metric.sphere 0 r)} =
      {z : ℂ | ‖z‖ = r ∧ ∀ w : ℂ, ‖w‖ = r → ‖f w‖ ≤ ‖f z‖} := by
    have hbdd : BddAbove ((norm ∘ f) '' Metric.sphere (0 : ℂ) r) :=
      ((isCompact_sphere (0 : ℂ) r).image (continuous_norm.comp hf.continuous)).bddAbove
    ext z
    simp only [Set.mem_setOf_eq]
    refine and_congr_right fun hz => ⟨fun h w hw => ?_, fun h => ?_⟩
    · rw [h]
      exact le_csSup hbdd ⟨w, by simpa using hw, rfl⟩
    · apply le_antisymm
      · exact le_csSup hbdd ⟨z, by simpa using hz, rfl⟩
      · refine csSup_le ⟨‖f z‖, z, by simpa using hz, rfl⟩ ?_
        rintro _ ⟨w, hw, rfl⟩
        exact h w (by simpa using hw)
  beta_reduce at h1
  rw [hset] at h1
  omega


end Swarm
