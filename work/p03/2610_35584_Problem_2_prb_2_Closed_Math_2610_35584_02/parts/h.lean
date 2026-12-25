
section transl
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
  [SecondCountableTopology V]

lemma lint_eq_eLpNorm {p : ℝ} (hp : 1 ≤ p) {f : X → V} (hf : AEStronglyMeasurable f μ) :
    ∫⁻ x, ‖f x‖ₑ ^ p ∂μ = eLpNorm f (ENNReal.ofReal p) μ ^ p := by
  have hp0 : 0 < p := by linarith
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0) (by simp) hf,
    ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hp0.ne',
    ENNReal.rpow_one]

lemma modN_tendsto {p : ℝ} (hp : 1 ≤ p) {f : X → V} (hf : Measurable f)
    (hfp : ∫⁻ x, ‖f x‖ₑ ^ p ∂μ ≠ ∞) : Tendsto (modN μ p f) (𝓝 0) (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  have hfs : AEStronglyMeasurable f μ := hf.aestronglyMeasurable
  set P : ℝ≥0∞ := ENNReal.ofReal p with hP
  haveI : Fact (1 ≤ P) := ⟨by rw [hP]; simpa using hp⟩
  have hmem : MemLp f P μ := by
    change eLpNorm f P μ < ⊤
    rw [lint_eq_eLpNorm μ hp hfs] at hfp
    exact lt_top_iff_ne_top.2 fun h => hfp (by rw [h, ENNReal.top_rpow_of_pos hp0])
  let g : X → C(X, X) := fun h => ⟨fun x => x + h, by fun_prop⟩
  have hg : Continuous g := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous fun z : X × X => z.2 + z.1
    fun_prop
  have hgm : ∀ h, MeasurePreserving (g h) μ μ := fun h => measurePreserving_add_right μ h
  have hc := (continuous_const (y := hmem.toLp f)).compMeasurePreservingLp hg hgm (by simp [hP])
  have h1 := (hc.tendsto 0)
  rw [tendsto_iff_edist_tendsto_0] at h1
  have h2 := (ENNReal.continuous_rpow_const (y := p)).tendsto 0 |>.comp h1
  rw [ENNReal.zero_rpow_of_pos hp0] at h2
  refine h2.congr fun h => ?_
  have h0 : Lp.compMeasurePreserving (g 0) (hgm 0) (hmem.toLp f) = hmem.toLp f := by
    apply Lp.ext
    refine (Lp.coeFn_compMeasurePreserving _ (hgm 0)).trans ?_
    refine Eventually.of_forall fun x => ?_
    simp [g]
  simp only [Function.comp]
  rw [h0, modN, lint_eq_eLpNorm μ hp
    (f := fun x => f (x + h) - f x) (by fun_prop), Lp.edist_def]
  congr 1
  refine eLpNorm_congr_ae ?_
  have e1 := Lp.coeFn_compMeasurePreserving (hmem.toLp f) (hgm h)
  have e2 := hmem.coeFn_toLp
  have e3 := (hgm h).quasiMeasurePreserving.ae e2
  filter_upwards [e1, e2, e3] with x h1 h2 h3
  simp only [Pi.sub_apply]
  rw [h1, h2]
  simp only [Function.comp]
  rw [h3]
  rfl

end transl

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
lemma enorm_clm_zero {l : X →L[ℝ] ℂ} (h : l = 0) : ‖l‖ₑ = 0 := by
  rw [← ofReal_norm, h, norm_zero, ENNReal.ofReal_zero]

lemma dct_aux {p : ℝ} (hp0 : 0 < p) {D : ℕ → X → ℂ} {g : X → ℝ≥0∞} (hD : ∀ n, Measurable (D n))
    (hg : Measurable g) (hgp : ∫⁻ x, g x ^ p ∂μ ≠ ∞) (hb : ∀ n x, ‖D n x‖ ≤ 2)
    (hlim : ∀ᵐ x ∂μ, g x = 0 ∨ Tendsto (fun n => ‖D n x‖) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ x, (‖D n x‖ₑ * g x) ^ p ∂μ) atTop (𝓝 0) := by
  have h2 : ∫⁻ x, (2 * g x) ^ p ∂μ ≠ ∞ := by
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
    rw [lintegral_const_mul' _ _ (two_rpow_ne_top p)]
    exact ENNReal.mul_ne_top (two_rpow_ne_top p) hgp
  have h4 : Tendsto (fun n => ∫⁻ x, (‖D n x‖ₑ * g x) ^ p ∂μ) atTop
      (𝓝 (∫⁻ _, (0 : ℝ≥0∞) ∂μ)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun x => (2 * g x) ^ p) ?_ ?_ h2 ?_
    · intro n
      exact (((hD n).enorm).mul hg).pow_const _
    · intro n
      refine Eventually.of_forall fun x => ?_
      dsimp only
      gcongr
      rw [← ofReal_norm]
      exact (ENNReal.ofReal_le_ofReal (hb n x)).trans (by simp)
    · filter_upwards [hlim, ae_lt_top' (by fun_prop) hgp] with x hx hx'
      have hgt : g x ≠ ∞ := fun h => by
        rw [h, ENNReal.top_rpow_of_pos hp0] at hx'; exact lt_irrefl _ hx'
      rcases hx with h | h
      · simp only [h, mul_zero, ENNReal.zero_rpow_of_pos hp0]
        exact tendsto_const_nhds
      · have h8 : Tendsto (fun n => ‖D n x‖ₑ) atTop (𝓝 0) := by
          simp_rw [← ofReal_norm]
          simpa using ENNReal.tendsto_ofReal h
        have h8' : Tendsto (fun n => ‖D n x‖ₑ * g x) atTop (𝓝 0) := by
          simpa using ENNReal.Tendsto.mul_const h8 (Or.inr hgt)
        have h9 := (ENNReal.continuous_rpow_const (y := p)).tendsto 0 |>.comp h8'
        rw [ENNReal.zero_rpow_of_pos hp0] at h9
        exact h9
  simpa using h4

set_option maxHeartbeats 1000000 in
theorem core_lp {p : ℝ} (hp : 1 ≤ p)
    {ψ : ℕ → X → ℂ} {G : ℕ → X → X →L[ℝ] ℂ} {ψ' : X → ℂ} {G' : X → X →L[ℝ] ℂ}
    (hψ : ∀ n, Measurable (ψ n)) (hG : ∀ n, Measurable (G n)) (hψ' : Measurable ψ')
    (hG' : Measurable G') (hR' : Rem μ ψ' G') (hGp : ∫⁻ x, ‖G' x‖ₑ ^ p ∂μ ≠ ∞)
    (h0 : Tendsto (fun n => ∫⁻ x, ‖ψ n x - ψ' x‖ₑ ^ p ∂μ) atTop (𝓝 0))
    (h1 : Tendsto (fun n => ∫⁻ x, ‖G n x - G' x‖ₑ ^ p ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫⁻ x, ‖PG (ψ n) (G n) x - PG ψ' G' x‖ₑ ^ p ∂μ) atTop (𝓝 0) := by
  have hp0 : 0 < p := by linarith
  have hvan := vanish μ hp hψ' hG' hR' hGp (modN_tendsto μ hp hG' hGp)
  let P : (X → ℂ) → X → ℂ := fun ψ x => (starRingEnd ℂ) (ψ x) / (‖ψ x‖ : ℂ)
  have hPm : ∀ {ψ : X → ℂ}, Measurable ψ → Measurable (P ψ) := fun {ψ} hψ => by
    refine Measurable.div ?_ ?_
    · exact Complex.continuous_conj.measurable.comp hψ
    · exact Complex.measurable_ofReal.comp hψ.norm
  let e : ℕ → ℝ≥0∞ := fun n => ∫⁻ x, (‖P (ψ n) x - P ψ' x‖ₑ * ‖G' x‖ₑ) ^ p ∂μ
  have hle : ∀ n, ∫⁻ x, ‖PG (ψ n) (G n) x - PG ψ' G' x‖ₑ ^ p ∂μ ≤
      2 ^ p * (∫⁻ x, ‖G n x - G' x‖ₑ ^ p ∂μ + e n) := by
    intro n
    have hGn := hG n
    rw [← lintegral_add_left (by fun_prop), ← lintegral_const_mul' _ _ (two_rpow_ne_top p)]
    refine lintegral_mono fun x => ?_
    refine le_trans ?_ (add_rpow_le hp _ _)
    gcongr
    have h2 : ‖PG (ψ n) (G n) x - PG ψ' G' x‖ ≤
        ‖G n x - G' x‖ + ‖P (ψ n) x - P ψ' x‖ * ‖G' x‖ := by
      have : PG (ψ n) (G n) x - PG ψ' G' x =
          P (ψ n) x • (G n x - G' x) + (P (ψ n) x - P ψ' x) • G' x := by
        simp only [PG, P]; module
      rw [this]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul]
      gcongr
      exact mul_le_of_le_one_left (norm_nonneg _) (unit_le _)
    rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_mul (norm_nonneg _), ← ENNReal.ofReal_add (norm_nonneg _) (by positivity)]
    exact ENNReal.ofReal_le_ofReal h2
  have he : Tendsto e atTop (𝓝 0) := by
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    have hm : TendstoInMeasure μ (fun n => ψ (ns n)) atTop ψ' := by
      apply tendstoInMeasure_of_tendsto_eLpNorm (p := ENNReal.ofReal p) (by simpa using hp0)
      have h3 := (ENNReal.continuous_rpow_const (y := 1 / p)).tendsto 0 |>.comp (h0.comp hns)
      rw [ENNReal.zero_rpow_of_pos (by positivity)] at h3
      refine h3.congr fun n => ?_
      have := (hψ (ns n)).sub hψ'
      simp only [Function.comp]
      rw [lint_eq_eLpNorm μ hp (f := fun x => ψ (ns n) x - ψ' x) this.aestronglyMeasurable,
        ← ENNReal.rpow_mul, mul_one_div_cancel hp0.ne', ENNReal.rpow_one]
      rfl
    obtain ⟨ms, _, hms⟩ := hm.exists_seq_tendsto_ae
    refine ⟨ms, ?_⟩
    refine dct_aux μ hp0 (D := fun n x => P (ψ (ns (ms n))) x - P ψ' x) (g := fun x => ‖G' x‖ₑ)
      (fun n => (hPm (hψ (ns (ms n)))).sub (hPm hψ')) hG'.enorm hGp (fun n x => ?_) ?_
    · refine (norm_sub_le _ _).trans ?_
      linarith [unit_le (ψ (ns (ms n)) x), unit_le (ψ' x)]
    · filter_upwards [hvan, hms] with x hx1 hx2
      by_cases hx : ψ' x = 0
      · left; exact enorm_clm_zero (hx1 hx)
      · right
        refine squeeze_zero (fun _ => norm_nonneg _) (fun n => unit_diff _ _ hx) ?_
        have := (tendsto_iff_norm_sub_tendsto_zero.1 hx2).const_mul 2 |>.div_const ‖ψ' x‖
        rw [mul_zero, zero_div] at this
        exact this
  have h5 := ENNReal.Tendsto.const_mul (h1.add he) (Or.inr (two_rpow_ne_top p))
  rw [add_zero, mul_zero] at h5
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h5 (fun _ => zero_le) hle
