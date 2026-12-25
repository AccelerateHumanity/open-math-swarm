import Mathlib

namespace Swarm

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

section Core

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.IsAddHaarMeasure]

def Rem (ψ : X → ℂ) (G : X → X →L[ℝ] ℂ) : Prop := ∀ h, ∀ᵐ x ∂μ, ‖ψ (x + h) - ψ x - G x h‖ₑ ≤
    ‖h‖ₑ * ∫⁻ s in Icc (0 : ℝ) 1, ‖G (x + s • h) - G x‖ₑ

/-- Weak gradient, operator valued. -/
def WG (ψ : X → ℂ) (G : X → X →L[ℝ] ℂ) : Prop :=
  LocallyIntegrable ψ μ ∧ LocallyIntegrable G μ ∧
    ∀ φ : X → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → ∀ v : X,
      ∫ x, ((fderiv ℝ φ x v : ℝ) : ℂ) * ψ x ∂μ = - ∫ x, ((φ x : ℝ) : ℂ) * G x v ∂μ

lemma line_lint {G : X → X →L[ℝ] ℂ} (hG : Measurable G) (h : X) (R : ℝ) :
    ∫⁻ x in ball 0 R, (∫⁻ s in Icc (0 : ℝ) 1, ‖G (x + s • h)‖ₑ) ∂μ ≤
      ∫⁻ x in ball 0 (R + ‖h‖), ‖G x‖ₑ ∂μ := by
  have hm : Measurable fun z : X × ℝ => ‖G (z.1 + z.2 • h)‖ₑ := by fun_prop
  rw [lintegral_lintegral_swap hm.aemeasurable]
  calc _ ≤ ∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ x in ball 0 (R + ‖h‖), ‖G x‖ₑ ∂μ := by
        refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
        rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball,
          ← lintegral_add_right_eq_self (μ := μ) _ (s • h)]
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ ball (0 : X) R
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem]
          rw [mem_ball_zero_iff] at hx ⊢
          have : ‖s • h‖ ≤ ‖h‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
            exact mul_le_of_le_one_left (norm_nonneg _) hs.2
          linarith [norm_add_le x (s • h)]
        · rw [Set.indicator_of_notMem hx]; exact zero_le
    _ = _ := by simp

lemma lint_ball_lt_top {F : Type*} [NormedAddCommGroup F] {f : X → F}
    (hf : LocallyIntegrable f μ) (R : ℝ) : ∫⁻ x in ball 0 R, ‖f x‖ₑ ∂μ < ∞ :=
  ((hf.integrableOn_isCompact (isCompact_closedBall (0 : X) R)).mono_set ball_subset_closedBall).2

lemma support_ball {φ : X → ℝ} (h : HasCompactSupport φ) :
    ∃ R : ℝ, 0 < R ∧ ∀ x, x ∉ ball (0 : X) R → φ x = 0 := by
  obtain ⟨R, hR⟩ := h.isCompact.isBounded.subset_ball (0 : X)
  refine ⟨max R 1, by positivity, fun x hx => ?_⟩
  by_contra hc
  exact hx (ball_subset_ball (le_max_left _ _) (hR (subset_tsupport φ hc)))

lemma line_integrable {G : X → X →L[ℝ] ℂ} (hG : Measurable G) (hGi : LocallyIntegrable G μ)
    (h : X) : ∀ᵐ x ∂μ, IntegrableOn (fun s : ℝ => G (x + s • h)) (Icc 0 1) := by
  have h1 : ∀ n : ℕ, ∀ᵐ x ∂μ, x ∈ ball (0 : X) n →
      ∫⁻ s in Icc (0 : ℝ) 1, ‖G (x + s • h)‖ₑ < ∞ := by
    intro n
    rw [← ae_restrict_iff' measurableSet_ball]
    have hm : Measurable fun z : X × ℝ => ‖G (z.1 + z.2 • h)‖ₑ := by fun_prop
    exact ae_lt_top hm.lintegral_prod_right'
      ((line_lint μ hG h n).trans_lt (lint_ball_lt_top μ hGi _)).ne
  filter_upwards [ae_all_iff.2 h1] with x hx
  obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
  exact ⟨(by fun_prop : Measurable fun s : ℝ => G (x + s • h)).aestronglyMeasurable,
    hx n (mem_ball_zero_iff.2 hn)⟩

lemma ftc {ψ : X → ℂ} {G : X → X →L[ℝ] ℂ} (hψ : Measurable ψ) (hG : Measurable G)
    (hW : WG μ ψ G) (h : X) :
    ∀ᵐ x ∂μ, ψ (x + h) - ψ x = ∫ s in Icc (0 : ℝ) 1, G (x + s • h) h := by
  obtain ⟨hψi, hGi, hw⟩ := hW
  have hmG : Measurable fun z : X × ℝ => G (z.1 + z.2 • h) h :=
    (ContinuousLinearMap.apply ℝ ℂ h).continuous.measurable.comp (by fun_prop)
  -- local integrability
  have hl1 : LocallyIntegrable (fun x => ψ (x + h) - ψ x) μ := by
    refine LocallyIntegrable.sub ?_ hψi
    have := (locallyIntegrable_map_homeomorph (Homeomorph.addRight h) (f := ψ) (μ := μ)).1
    rw [show Measure.map (Homeomorph.addRight h) μ = μ from map_add_right_eq_self μ h] at this
    exact this hψi
  have hfin : ∀ R : ℝ, ∫⁻ x in ball 0 R, (∫⁻ s in Icc (0 : ℝ) 1, ‖G (x + s • h) h‖ₑ) ∂μ < ∞ := by
    intro R
    calc _ ≤ ∫⁻ x in ball 0 R, (‖h‖ₑ * ∫⁻ s in Icc (0 : ℝ) 1, ‖G (x + s • h)‖ₑ) ∂μ := by
          refine lintegral_mono fun x => ?_
          rw [← lintegral_const_mul _ (by fun_prop)]
          refine lintegral_mono fun s => ?_
          rw [mul_comm]
          exact (G (x + s • h)).le_opENorm h
      _ ≤ ‖h‖ₑ * ∫⁻ x in ball 0 (R + ‖h‖), ‖G x‖ₑ ∂μ := by
          rw [lintegral_const_mul]
          · exact mul_le_mul_right (line_lint μ hG h R) _
          · exact Measurable.lintegral_prod_right' (f := fun z : X × ℝ => ‖G (z.1 + z.2 • h)‖ₑ)
              (by fun_prop)
      _ < ∞ := ENNReal.mul_lt_top enorm_lt_top (lint_ball_lt_top μ hGi _)
  have hl2 : LocallyIntegrable (fun x => ∫ s in Icc (0 : ℝ) 1, G (x + s • h) h) μ := by
    rw [locallyIntegrable_iff]
    intro K hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_ball (0 : X)
    refine IntegrableOn.mono_set ?_ hR
    refine ⟨(hmG.stronglyMeasurable.integral_prod_right').aestronglyMeasurable, ?_⟩
    refine lt_of_le_of_lt (lintegral_mono fun x => ?_) (hfin R)
    exact enorm_integral_le_lintegral_enorm _
  refine ae_eq_of_integral_contDiff_smul_eq hl1 hl2 fun φ hφ hφc => ?_
  obtain ⟨R, hR0, hR⟩ := support_ball hφc
  obtain ⟨Cφ, hCφ⟩ := hφc.exists_bound_of_continuous hφ.continuous
  have hdc : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv (by simp)
  obtain ⟨Cd, hCd⟩ := (hφc.fderiv ℝ).exists_bound_of_continuous hdc
  have hd0 : ∀ x, x ∉ ball (0 : X) (R + 1) → fderiv ℝ φ x = 0 := by
    intro x hx
    have : φ =ᶠ[𝓝 x] fun _ => 0 := by
      have hx' : x ∈ (closedBall (0 : X) R)ᶜ := by
        simp only [mem_ball_zero_iff, not_lt, mem_compl_iff, mem_closedBall_zero_iff, not_le] at *
        linarith
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx'] with y hy
      exact hR y fun hc => hy (ball_subset_closedBall hc)
    rw [this.fderiv_eq]; simp
  -- first Fubini
  have hint1 : Integrable (fun z : X × ℝ => ((φ z.1 : ℝ) : ℂ) * G (z.1 + z.2 • h) h)
      (μ.prod (volume.restrict (Icc (0 : ℝ) 1))) := by
    have hm : Measurable fun z : X × ℝ => ((φ z.1 : ℝ) : ℂ) * G (z.1 + z.2 • h) h :=
      (Complex.measurable_ofReal.comp (hφ.continuous.measurable.comp measurable_fst)).mul hmG
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ hm.enorm.aemeasurable]
    calc _ ≤ ∫⁻ x, (ball (0 : X) R).indicator (fun x => ENNReal.ofReal Cφ *
          ∫⁻ s in Icc (0 : ℝ) 1, ‖G (x + s • h) h‖ₑ) x ∂μ := by
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ ball (0 : X) R
          · rw [Set.indicator_of_mem hx, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            refine lintegral_mono fun s => ?_
            rw [enorm_mul]
            gcongr
            rw [← ofReal_norm, Complex.norm_real]
            exact ENNReal.ofReal_le_ofReal (hCφ x)
          · simp [hR x hx]
      _ < ∞ := by
          rw [lintegral_indicator measurableSet_ball, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hfin R)
  -- second Fubini
  have hint2 : Integrable (fun z : ℝ × X => ((fderiv ℝ φ (z.2 - z.1 • h) h : ℝ) : ℂ) * ψ z.2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod μ) := by
    have hc : Continuous fun z : ℝ × X => ((fderiv ℝ φ (z.2 - z.1 • h) h : ℝ) : ℂ) := by fun_prop
    have hm : Measurable fun z : ℝ × X => ((fderiv ℝ φ (z.2 - z.1 • h) h : ℝ) : ℂ) * ψ z.2 :=
      hc.measurable.mul (hψ.comp measurable_snd)
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, lintegral_prod _ hm.enorm.aemeasurable]
    calc _ ≤ ∫⁻ s in Icc (0 : ℝ) 1, ENNReal.ofReal (Cd * ‖h‖) *
          ∫⁻ x in ball 0 (R + 1 + ‖h‖), ‖ψ x‖ₑ ∂μ := by
          refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← lintegral_indicator measurableSet_ball]
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ ball (0 : X) (R + 1 + ‖h‖)
          · rw [Set.indicator_of_mem hx, enorm_mul]
            gcongr
            rw [← ofReal_norm, Complex.norm_real]
            exact ENNReal.ofReal_le_ofReal (((fderiv ℝ φ _).le_opNorm h).trans
              (mul_le_mul_of_nonneg_right (hCd _) (norm_nonneg _)))
          · have : x - s • h ∉ ball (0 : X) (R + 1) := by
              rw [mem_ball_zero_iff, not_lt] at hx ⊢
              have h1 : ‖s • h‖ ≤ ‖h‖ := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
                exact mul_le_of_le_one_left (norm_nonneg _) hs.2
              linarith [norm_sub_norm_le x (s • h)]
            simp [hd0 _ this]
      _ < ∞ := by
          rw [setLIntegral_const]
          exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
            (lint_ball_lt_top μ hψi _)) (by simp)
  have hφm : ∀ s : ℝ, ∫ x, ((φ x : ℝ) : ℂ) * G (x + s • h) h ∂μ =
      - ∫ x, ((fderiv ℝ φ (x - s • h) h : ℝ) : ℂ) * ψ x ∂μ := by
    intro s
    have h1 := hw (fun x => φ (x - s • h)) (hφ.comp (contDiff_id.sub contDiff_const))
      (hφc.comp_homeomorph (Homeomorph.subRight (s • h))) h
    have h2 : ∀ x, fderiv ℝ (fun x => φ (x - s • h)) x = fderiv ℝ φ (x - s • h) := fun x =>
      fderiv_comp_sub_right _
    simp only [h2] at h1
    rw [h1, neg_neg, ← integral_add_right_eq_self (μ := μ) _ (s • h)]
    simp
  have hline : ∀ x, ∫ s in Icc (0 : ℝ) 1, ((fderiv ℝ φ (x - s • h) h : ℝ) : ℂ) * ψ x =
      ((φ x - φ (x - h) : ℝ) : ℂ) * ψ x := by
    intro x
    rw [integral_mul_const]
    congr 1
    rw [integral_ofReal]
    congr 1
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hder : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => - φ (x - s • h))
        (fderiv ℝ φ (x - s • h) h) s := by
      intro s _
      have h1 : HasDerivAt (fun s : ℝ => x - s • h) (-h) s := by
        simpa using ((hasDerivAt_id s).smul_const h).const_sub x
      have h2 := ((hφ.differentiable (by simp)) (x - s • h)).hasFDerivAt.comp_hasDerivAt s h1
      simpa using h2.neg
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp; ring
  have hφψ : ∀ v : X, Integrable (fun x => ((φ (x + v) : ℝ) : ℂ) * ψ x) μ := by
    intro v
    have := hψi.integrable_smul_left_of_hasCompactSupport (g := fun x => φ (x + v)) (by fun_prop)
      (hφc.comp_homeomorph (Homeomorph.addRight v))
    simpa [Complex.real_smul] using this
  symm
  simp only [Complex.real_smul]
  calc ∫ x, (((φ x : ℝ) : ℂ) * ∫ s in Icc (0 : ℝ) 1, G (x + s • h) h) ∂μ =
        ∫ x, (∫ s in Icc (0 : ℝ) 1, ((φ x : ℝ) : ℂ) * G (x + s • h) h) ∂μ := by
        congr 1; ext x; rw [integral_const_mul]
    _ = ∫ s in Icc (0 : ℝ) 1, ∫ x, ((φ x : ℝ) : ℂ) * G (x + s • h) h ∂μ :=
        integral_integral_swap hint1
    _ = - ∫ s in Icc (0 : ℝ) 1, ∫ x, ((fderiv ℝ φ (x - s • h) h : ℝ) : ℂ) * ψ x ∂μ := by
        rw [← integral_neg]; congr 1; ext s; exact hφm s
    _ = - ∫ x, (∫ s in Icc (0 : ℝ) 1, ((fderiv ℝ φ (x - s • h) h : ℝ) : ℂ) * ψ x) ∂μ := by
        rw [integral_integral_swap hint2]
    _ = - ∫ x, ((φ x - φ (x - h) : ℝ) : ℂ) * ψ x ∂μ := by simp only [hline]
    _ = ∫ x, ((φ (x - h) : ℝ) : ℂ) * ψ x ∂μ - ∫ x, ((φ x : ℝ) : ℂ) * ψ x ∂μ := by
        rw [← integral_sub, ← integral_neg]
        · congr 1; ext x; push_cast; ring
        · simpa [sub_eq_add_neg] using hφψ (-h)
        · simpa using hφψ 0
    _ = ∫ x, ((φ x : ℝ) : ℂ) * ψ (x + h) ∂μ - ∫ x, ((φ x : ℝ) : ℂ) * ψ x ∂μ := by
        congr 1
        rw [← integral_add_right_eq_self (μ := μ) _ h]
        simp
    _ = _ := by
        rw [← integral_sub]
        · congr 1; ext x; ring
        · have := (hφψ (-h)).comp_add_right h
          simpa using this
        · simpa using hφψ 0

lemma WG.rem {ψ : X → ℂ} {G : X → X →L[ℝ] ℂ} (hψ : Measurable ψ) (hG : Measurable G)
    (hW : WG μ ψ G) : Rem μ ψ G := by
  intro h
  filter_upwards [ftc μ hψ hG hW h, line_integrable μ hG hW.2.1 h] with x h1 h2
  have h3 : IntegrableOn (fun s : ℝ => G (x + s • h) h) (Icc 0 1) :=
    (ContinuousLinearMap.apply ℝ ℂ h).integrable_comp h2
  have h4 : ψ (x + h) - ψ x - G x h = ∫ s in Icc (0 : ℝ) 1, (G (x + s • h) - G x) h := by
    simp only [ContinuousLinearMap.sub_apply]
    rw [integral_sub h3 (by simp), h1]; simp
  rw [h4]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [← lintegral_const_mul' _ _ enorm_ne_top]
  refine lintegral_mono fun s => ?_
  rw [mul_comm]
  exact (G (x + s • h) - G x).le_opENorm h

end Core
end Swarm
