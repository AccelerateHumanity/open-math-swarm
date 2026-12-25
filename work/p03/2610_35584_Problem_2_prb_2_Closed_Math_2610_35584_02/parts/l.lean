
section smooth
variable {d : ℕ}

lemma isWeakGrad_smooth {f : E d → ℂ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    IsWeakGrad f (fun i x => fderiv ℝ f x (EuclideanSpace.single i 1)) := by
  have hfd : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  refine ⟨hf.continuous.locallyIntegrable, fun i => ⟨?_, fun φ hφ hc => ?_⟩⟩
  · exact (by fun_prop : Continuous fun x => fderiv ℝ f x _).locallyIntegrable
  · set v : E d := EuclideanSpace.single i 1
    have hfv : Continuous fun x => fderiv ℝ f x v := by fun_prop
    have hd : ∀ x, fderiv ℝ (fun x => ((φ x : ℝ) : ℂ)) x v = ((fderiv ℝ φ x v : ℝ) : ℂ) := by
      intro x
      have h1 : HasFDerivAt φ (fderiv ℝ φ x) x := (hφ.differentiable (by simp) x).hasFDerivAt
      have h2 := (Complex.ofRealCLM.hasFDerivAt (x := φ x)).comp x h1
      rw [show (fun x => ((φ x : ℝ) : ℂ)) = Complex.ofRealCLM ∘ φ from rfl, h2.fderiv]
      simp
    have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℂ) (μ := volume)
      (f := fun x => ((φ x : ℝ) : ℂ)) (g := f) (v := v)
      (by simp only [hd]
          exact test_integrable hf.continuous.locallyIntegrable (dtest_cont hφ v) (dtest_supp hc v))
      (test_integrable hfv.locallyIntegrable hφ.continuous hc)
      (test_integrable hf.continuous.locallyIntegrable hφ.continuous hc)
      (fun x _ => (Complex.ofRealCLM.differentiableAt).comp x (hφ.differentiable (by simp) x))
      (fun x _ => hf.differentiable (by simp) x)
    simp only [hd] at h
    rw [h, neg_neg]

lemma slob_finite {f : E d → ℂ} (hd : 1 ≤ d) (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f)
    {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ < 1) {p : ℝ≥0∞} (hp : 1 ≤ p) : slobodeckij σ p f < ∞ := by
  rcases h0.eq_or_lt with h0 | h0
  · simp [slobodeckij, ← h0]
  haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨L, hL⟩ := hf.lipschitzWith_of_hasCompactSupport hc (by simp)
  have hLn : ∀ x y, ‖f x - f y‖ ≤ L * ‖x - y‖ := fun x y => hL.norm_sub_le x y
  by_cases hpt : p = ∞
  · subst hpt
    obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hf.continuous
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
    rw [slobodeckij, if_neg h0.ne']
    have hm : Measurable fun z : E d × E d =>
      ‖f z.1 - f z.2‖ / ‖z.1 - z.2‖ ^ ((d : ℝ) / (∞ : ℝ≥0∞).toReal + σ) := by
      have := hf.continuous.measurable
      fun_prop
    refine (eLpNorm_le_of_ae_bound (C := L + 2 * M) hm.aestronglyMeasurable
      (Eventually.of_forall fun z => ?_)).trans_lt (by simp)
    simp only [ENNReal.toReal_top, div_zero, zero_add]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
    by_cases hz : ‖z.1 - z.2‖ ≤ 1
    · by_cases hz0 : ‖z.1 - z.2‖ = 0
      · have := hLn z.1 z.2
        rw [hz0] at this ⊢
        rw [mul_zero] at this
        exact this.trans (by positivity)
      · have hpos : 0 < ‖z.1 - z.2‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz0)
        have : ‖z.1 - z.2‖ ≤ ‖z.1 - z.2‖ ^ σ := by
          conv_lhs => rw [← Real.rpow_one ‖z.1 - z.2‖]
          exact Real.rpow_le_rpow_of_exponent_ge hpos hz h1.le
        calc _ ≤ L * ‖z.1 - z.2‖ := hLn _ _
          _ ≤ (L + 2 * M) * ‖z.1 - z.2‖ ^ σ := by gcongr; linarith
    · push Not at hz
      have h2 : 1 ≤ ‖z.1 - z.2‖ ^ σ := Real.one_le_rpow hz.le h0.le
      calc _ ≤ ‖f z.1‖ + ‖f z.2‖ := norm_sub_le _ _
        _ ≤ (L + 2 * M) * 1 := by linarith [hM z.1, hM z.2, L.coe_nonneg]
        _ ≤ _ := by gcongr
  have hp1 : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]; exact (ENNReal.toReal_le_toReal (by simp) hpt).2 hp
  have hfm := hf.continuous.measurable
  have hq0 : 0 < p.toReal := by linarith
  refine lt_top_iff_ne_top.2 (ne_top_of_rpow hq0 ?_)
  rw [slob_rpow h0 hp hpt hfm]
  set q := p.toReal with hq
  set b : ℝ := d + σ * q with hb
  have hb0 : 0 < b := by positivity
  have hfr : Module.finrank ℝ (E d) = d := by simp
  refine ne_top_of_le_ne_top ?_ (tot_le volume (r := rr 0) hp1 hfm)
  refine ENNReal.add_ne_top.2 ⟨?_, ?_⟩
  swap
  · refine ENNReal.mul_ne_top (far_const volume (by rw [hfr, hb]; linarith [mul_pos h0 hq0])
      (rr_pos 0)) ?_
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (two_rpow_ne_top q) (by simp)) ?_
    rw [← lp_rpow hp hpt hfm]
    exact ENNReal.rpow_ne_top_of_nonneg hq0.le (hf.continuous.memLp_of_hasCompactSupport hc).ne
  -- the near part
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_ball (0 : E d)
  have hf0 : ∀ x, x ∉ ball (0 : E d) R → f x = 0 := fun x hx => by
    by_contra h; exact hx (hR (subset_tsupport f h))
  set c : ℝ≥0∞ := (L : ℝ≥0∞) ^ q * volume (ball (0 : E d) (R + 1)) with hcdef
  have hct : c ≠ ∞ := ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hq0.le (by simp))
    measure_ball_lt_top.ne
  have hmod : ∀ h ∈ ball (0 : E d) 1, modN volume q f h ≤ ‖h‖ₑ ^ q * c := by
    intro h hh
    rw [mem_ball_zero_iff] at hh
    calc _ ≤ ∫⁻ x, (ball (0 : E d) (R + 1)).indicator (fun _ => ((L : ℝ≥0∞) * ‖h‖ₑ) ^ q) x := by
          refine lintegral_mono fun x => ?_
          by_cases hx : x ∈ ball (0 : E d) (R + 1)
          · rw [Set.indicator_of_mem hx]
            gcongr
            have := hLn (x + h) x
            rw [add_sub_cancel_left] at this
            rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal,
              ← ENNReal.ofReal_mul (by positivity)]
            exact ENNReal.ofReal_le_ofReal this
          · rw [mem_ball_zero_iff, not_lt] at hx
            have h3 : x ∉ ball (0 : E d) R := by rw [mem_ball_zero_iff]; linarith
            have h4 : x + h ∉ ball (0 : E d) R := by
              rw [mem_ball_zero_iff]
              have := norm_sub_le (x + h) h
              rw [add_sub_cancel_right] at this
              linarith
            rw [hf0 _ h3, hf0 _ h4]; simp [hq0]
      _ = _ := by
          rw [lintegral_indicator measurableSet_ball, setLIntegral_const,
            ENNReal.mul_rpow_of_nonneg _ _ hq0.le]; ring
  set β := volume (ball (0 : E d) 1) with hβ
  have hβt : β ≠ ∞ := measure_ball_lt_top.ne
  have hr01 : ∀ j, ball (0 : E d) (rr j) ⊆ ball 0 1 := fun j => by
    have := ball_subset_ball (x := (0 : E d)) (rr_anti (Nat.zero_le j))
    simpa [rr] using this
  refine ne_top_of_le_ne_top ?_ (ball_le_sum volume hb0 0 (measurable_modN volume hfm))
  refine ENNReal.mul_ne_top (two_rpow_ne_top b) ?_
  set D : ℝ≥0∞ := 2 ^ (σ * q - q) with hD
  have hD1 : D < 1 := by
    rw [hD, show σ * q - q = -(q - σ * q) by ring, ENNReal.rpow_neg]
    exact ENNReal.inv_lt_one.2 (one_lt_two_rpow (by nlinarith))
  have hterm : ∀ j : ℕ, ((2 : ℝ≥0∞) ^ b) ^ (0 + j) *
      ∫⁻ h in ball 0 (rr (0 + j)), modN volume q f h ≤ D ^ j * (c * β) := by
    intro j
    rw [zero_add]
    calc _ ≤ ((2 : ℝ≥0∞) ^ b) ^ j * ∫⁻ h in ball (0 : E d) (rr j), ENNReal.ofReal (rr j) ^ q * c := by
          refine mul_le_mul_right ?_ _
          refine setLIntegral_mono' measurableSet_ball fun h hh => (hmod h (hr01 j hh)).trans ?_
          gcongr
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (mem_ball_zero_iff.1 hh).le
      _ = (((2 : ℝ≥0∞) ^ b) ^ j * ((2 : ℝ≥0∞) ^ (-q)) ^ j * (2⁻¹ ^ d) ^ j) * (c * β) := by
          rw [setLIntegral_const, ball_rr, hfr]
          have : ENNReal.ofReal (rr j) ^ q = ((2 : ℝ≥0∞) ^ (-q)) ^ j := by
            rw [← ofReal_rr_rpow, neg_neg]
          rw [this]; ring
      _ = _ := by
          rw [← mul_pow, ← mul_pow]
          congr 2
          have : (2⁻¹ : ℝ≥0∞) ^ d = 2 ^ (-(d : ℝ)) := by
            rw [ENNReal.rpow_neg, ENNReal.rpow_natCast, ENNReal.inv_pow]
          rw [this, ← ENNReal.rpow_add _ _ (by norm_num) (by norm_num),
            ← ENNReal.rpow_add _ _ (by norm_num) (by norm_num), hD, hb]
          congr 1; ring
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hterm)
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hD1).ne')
    (ENNReal.mul_ne_top hct hβt)

lemma aux_finite (hd : 1 ≤ d) {σ : ℝ} (h0 : 0 ≤ σ) (h1 : σ < 1) {p : ℝ≥0∞} (hp : 1 ≤ p) (m : ℕ) :
    ∀ {f : E d → ℂ}, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f → sobolevNormAux σ p m f < ∞ := by
  induction m with
  | zero =>
    intro f hf hc
    exact ENNReal.add_lt_top.2 ⟨(hf.continuous.memLp_of_hasCompactSupport hc),
      slob_finite hd hf hc h0 h1 hp⟩
  | succ m ih =>
    intro f hf hc
    refine ENNReal.add_lt_top.2 ⟨(hf.continuous.memLp_of_hasCompactSupport hc), ?_⟩
    refine lt_of_le_of_lt (iInf₂_le _ (isWeakGrad_smooth hf)) ?_
    refine ENNReal.sum_lt_top.2 fun i _ => ih ?_ ?_
    · exact (hf.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
    · exact hc.fderiv_apply ℝ _

lemma IsWeakGrad.smul {f : E d → ℂ} {g : Fin d → E d → ℂ} (h : IsWeakGrad f g) (c : ℂ) :
    IsWeakGrad (c • f) (fun i => c • g i) := by
  refine ⟨h.1.smul c, fun i => ⟨(h.2 i).1.smul c, fun φ hφ hc => ?_⟩⟩
  have e := (h.2 i).2 φ hφ hc
  have e1 : ∀ x, ((fderiv ℝ φ x (EuclideanSpace.single i 1) : ℝ) : ℂ) * (c • f) x =
      c * (((fderiv ℝ φ x (EuclideanSpace.single i 1) : ℝ) : ℂ) * f x) := fun x => by
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  have e2 : ∀ x, ((φ x : ℝ) : ℂ) * (c • g i) x = c * (((φ x : ℝ) : ℂ) * g i x) := fun x => by
    simp only [Pi.smul_apply, smul_eq_mul]; ring
  simp only [e1, e2]
  rw [integral_const_mul, integral_const_mul, e]; ring

lemma aux_smul {σ : ℝ} {p : ℝ≥0∞} {c : ℂ} (hc : c ≠ 0) (m : ℕ) :
    ∀ f : E d → ℂ, sobolevNormAux σ p m (c • f) ≤ ‖c‖ₑ * sobolevNormAux σ p m f := by
  have hc0 : ‖c‖ₑ ≠ 0 := by simpa using hc
  induction m with
  | zero =>
    intro f
    simp only [sobolevNormAux]
    rw [mul_add]
    refine add_le_add eLpNorm_const_smul_le ?_
    unfold slobodeckij
    split_ifs
    · simp
    have : (fun z : E d × E d => ‖(c • f) z.1 - (c • f) z.2‖ /
        ‖z.1 - z.2‖ ^ ((d : ℝ) / p.toReal + σ)) =
        ‖c‖ • fun z : E d × E d => ‖f z.1 - f z.2‖ / ‖z.1 - z.2‖ ^ ((d : ℝ) / p.toReal + σ) := by
      ext z
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, norm_mul, mul_div_assoc]
    rw [this]
    refine eLpNorm_const_smul_le.trans (le_of_eq ?_)
    rw [← ofReal_norm, norm_norm, ofReal_norm]
  | succ m ih =>
    intro f
    simp only [sobolevNormAux]
    rw [mul_add]
    refine add_le_add eLpNorm_const_smul_le ?_
    rw [ENNReal.mul_iInf_of_ne hc0 enorm_ne_top]
    refine le_iInf fun g => ?_
    rw [ENNReal.mul_iInf_of_ne hc0 enorm_ne_top]
    refine le_iInf fun hg => ?_
    refine (iInf₂_le _ (hg.smul c)).trans ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => ih (g i)

lemma aux_ge {σ : ℝ} {p : ℝ≥0∞} (m : ℕ) (f : E d → ℂ) :
    eLpNorm f p volume ≤ sobolevNormAux σ p m f := by
  cases m <;> exact le_self_add

end smooth
