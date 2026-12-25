
section suff
variable {d : ℕ}

lemma tendsto_of_rpow {q : ℝ} (hq : 0 < q) {f : ℕ → ℝ≥0∞}
    (h : Tendsto (fun n => f n ^ q) atTop (𝓝 0)) : Tendsto f atTop (𝓝 0) := by
  have h3 := (ENNReal.continuous_rpow_const (y := 1 / q)).tendsto 0 |>.comp h
  rw [ENNReal.zero_rpow_of_pos (by positivity)] at h3
  refine h3.congr fun n => ?_
  simp only [Function.comp]
  rw [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]

lemma tendsto_rpow {q : ℝ} (hq : 0 < q) {f : ℕ → ℝ≥0∞}
    (h : Tendsto f atTop (𝓝 0)) : Tendsto (fun n => f n ^ q) atTop (𝓝 0) := by
  have h3 := (ENNReal.continuous_rpow_const (y := q)).tendsto 0 |>.comp h
  rwa [ENNReal.zero_rpow_of_pos hq] at h3

lemma ne_top_of_rpow {q : ℝ} (hq : 0 < q) {x : ℝ≥0∞} (h : x ^ q ≠ ∞) : x ≠ ∞ := by
  rintro rfl; exact h (ENNReal.top_rpow_of_pos hq)

lemma tendsto_sq {f g : ℕ → ℝ≥0∞} (h : Tendsto g atTop (𝓝 0)) (hfg : ∀ n, f n ≤ g n) :
    Tendsto f atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) hfg

lemma tot_comp_le {p b : ℝ} (hp : 1 ≤ p) (F : E d → E d →L[ℝ] ℂ) (i : Fin d) :
    tot volume p b (fun x => F x (EuclideanSpace.single i 1)) ≤ tot volume p b F := by
  unfold tot modN
  refine lintegral_mono fun h => mul_le_mul_right (lintegral_mono fun x => ?_) _
  refine ENNReal.rpow_le_rpow ?_ (by linarith)
  rw [← ContinuousLinearMap.sub_apply]
  exact apply_single_enorm_le _ i

lemma lp_comp_le {p : ℝ} (hp : 1 ≤ p) (F : E d → E d →L[ℝ] ℂ) (i : Fin d) :
    ∫⁻ x, ‖F x (EuclideanSpace.single i 1)‖ₑ ^ p ≤ ∫⁻ x, ‖F x‖ₑ ^ p :=
  lintegral_mono fun x => ENNReal.rpow_le_rpow (apply_single_enorm_le _ i) (by linarith)

/-- Sufficiency for measurable data: finiteness. -/
lemma suff_fin_meas (hd : 1 ≤ d) {σ : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞) (hσ0 : 0 ≤ σ)
    (hσ : σ * p.toReal < 1) {ψ : E d → ℂ} {g : Fin d → E d → ℂ} (hψ : Measurable ψ)
    (hg : ∀ i, Measurable (g i)) (hW : IsWeakGrad ψ g)
    (h1 : ∀ i, eLpNorm (g i) p volume ≠ ∞) (h2 : ∀ i, slobodeckij σ p (g i) ≠ ∞) (i : Fin d) :
    eLpNorm (phaseGrad ψ g i) p volume + slobodeckij σ p (phaseGrad ψ g i) < ∞ := by
  have hp1 : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]; exact (ENNReal.toReal_le_toReal (by simp) hpt).2 hp
  set q := p.toReal with hq
  have hq0 : 0 < q := by linarith
  have hGm := measurable_opG hg
  have hFm := measurable_PG hψ hGm
  have hcd : (d : ℝ≥0∞) ^ (q - 1) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)
  have hfe : phaseGrad ψ g i = fun x => PG ψ (opG g) x (EuclideanSpace.single i 1) :=
    funext fun x => phaseGrad_eq ψ g i x
  have hfm : Measurable (phaseGrad ψ g i) := by
    rw [hfe]
    exact (ContinuousLinearMap.apply ℝ ℂ
      (EuclideanSpace.single i (1 : ℝ) : E d)).continuous.measurable.comp hFm
  have hGp : ∫⁻ x, ‖opG g x‖ₑ ^ q ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hcd ?_) (lp_opG_le hp1 hg)
    refine (ENNReal.sum_lt_top.2 fun j _ => ?_).ne
    rw [← lp_rpow hp hpt (hg j)]
    exact ENNReal.rpow_lt_top_of_nonneg hq0.le (h1 j)
  refine ENNReal.add_lt_top.2 ⟨?_, ?_⟩
  · refine lt_top_iff_ne_top.2 (ne_top_of_rpow hq0 ?_)
    rw [lp_rpow hp hpt hfm, hfe]
    refine ne_top_of_le_ne_top hGp ((lp_comp_le hp1 _ i).trans (lintegral_mono fun x => ?_))
    exact ENNReal.rpow_le_rpow (enorm_PG_le _ _ x) hq0.le
  · rcases hσ0.eq_or_lt with h0 | h0
    · simp [slobodeckij, ← h0]
    refine lt_top_iff_ne_top.2 (ne_top_of_rpow hq0 ?_)
    rw [slob_rpow h0 hp hpt hfm, hfe]
    refine ne_top_of_le_ne_top ?_ (tot_comp_le hp1 _ i)
    haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have hfr : (Module.finrank ℝ (E d) : ℝ) = d := by simp
    rw [← hfr]
    refine core_fin volume hp1 (by positivity) hσ hψ hGm (hW.wg.rem volume hψ hGm) hGp ?_
    rw [hfr]
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hcd ?_) (tot_opG_le hp1 hg)
    refine (ENNReal.sum_lt_top.2 fun j _ => ?_).ne
    rw [← slob_rpow h0 hp hpt (hg j)]
    exact ENNReal.rpow_lt_top_of_nonneg hq0.le (h2 j)

/-- Sufficiency for measurable data: convergence. -/
lemma suff_conv_meas (hd : 1 ≤ d) {σ : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) (hpt : p ≠ ∞) (hσ0 : 0 ≤ σ)
    (hσ : σ * p.toReal < 1) {ψ : E d → ℂ} {g : Fin d → E d → ℂ} (hψ : Measurable ψ)
    (hg : ∀ i, Measurable (g i)) (hW : IsWeakGrad ψ g)
    {ψn : ℕ → E d → ℂ} {gn : ℕ → Fin d → E d → ℂ} (hψn : ∀ n, Measurable (ψn n))
    (hgn : ∀ n i, Measurable (gn n i)) (hWn : ∀ n, IsWeakGrad (ψn n) (gn n))
    (h1 : ∀ i, eLpNorm (g i) p volume ≠ ∞) (h2 : ∀ i, slobodeckij σ p (g i) ≠ ∞)
    (t0 : Tendsto (fun n => eLpNorm (ψn n - ψ) p volume) atTop (𝓝 0))
    (t1 : ∀ i, Tendsto (fun n => eLpNorm (gn n i - g i) p volume) atTop (𝓝 0))
    (t2 : ∀ i, Tendsto (fun n => slobodeckij σ p (gn n i - g i)) atTop (𝓝 0)) (i : Fin d) :
    Tendsto (fun n => eLpNorm (phaseGrad (ψn n) (gn n) i - phaseGrad ψ g i) p volume +
      slobodeckij σ p (phaseGrad (ψn n) (gn n) i - phaseGrad ψ g i)) atTop (𝓝 0) := by
  have hp1 : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]; exact (ENNReal.toReal_le_toReal (by simp) hpt).2 hp
  set q := p.toReal with hq
  have hq0 : 0 < q := by linarith
  have hGm := measurable_opG hg
  have hGnm := fun n => measurable_opG (hgn n)
  have hFm := measurable_PG hψ hGm
  have hFnm := fun n => measurable_PG (hψn n) (hGnm n)
  have hcd : (d : ℝ≥0∞) ^ (q - 1) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)
  have hfe : ∀ n, phaseGrad (ψn n) (gn n) i - phaseGrad ψ g i =
      fun x => (PG (ψn n) (opG (gn n)) x - PG ψ (opG g) x) (EuclideanSpace.single i 1) :=
    fun n => funext fun x => by
      rw [Pi.sub_apply, phaseGrad_eq, phaseGrad_eq, ContinuousLinearMap.sub_apply]
  have hfm : ∀ n, Measurable (phaseGrad (ψn n) (gn n) i - phaseGrad ψ g i) := fun n => by
    rw [hfe]
    exact (ContinuousLinearMap.apply ℝ ℂ
      (EuclideanSpace.single i (1 : ℝ) : E d)).continuous.measurable.comp ((hFnm n).sub hFm)
  have hGp : ∫⁻ x, ‖opG g x‖ₑ ^ q ≠ ∞ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hcd ?_) (lp_opG_le hp1 hg)
    refine (ENNReal.sum_lt_top.2 fun j _ => ?_).ne
    rw [← lp_rpow hp hpt (hg j)]
    exact ENNReal.rpow_lt_top_of_nonneg hq0.le (h1 j)
  have hdm : ∀ n j, Measurable ((gn n - g) j) := fun n j => (hgn n j).sub (hg j)
  have hsum : ∀ {f : ℕ → Fin d → ℝ≥0∞}, (∀ j, Tendsto (fun n => f n j) atTop (𝓝 0)) →
      Tendsto (fun n => (d : ℝ≥0∞) ^ (q - 1) * ∑ j, f n j) atTop (𝓝 0) := by
    intro f hf
    have h3 := ENNReal.Tendsto.const_mul (tendsto_finset_sum Finset.univ fun j _ => hf j)
      (Or.inr hcd)
    simpa using h3
  have c0 : Tendsto (fun n => ∫⁻ x, ‖ψn n x - ψ x‖ₑ ^ q) atTop (𝓝 0) := by
    refine (tendsto_rpow hq0 t0).congr fun n => ?_
    rw [lp_rpow hp hpt ((hψn n).sub hψ)]; rfl
  have c1 : Tendsto (fun n => ∫⁻ x, ‖opG (gn n) x - opG g x‖ₑ ^ q) atTop (𝓝 0) := by
    refine tendsto_sq (hsum fun j => tendsto_rpow hq0 (t1 j)) fun n => ?_
    simp only [opG_sub]
    refine (lp_opG_le hp1 (hdm n)).trans (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hq, lp_rpow hp hpt ((hgn n j).sub (hg j))]; rfl
  have r0 := hW.wg.rem volume hψ hGm
  have rn := fun n => (hWn n).wg.rem volume (hψn n) (hGnm n)
  have c3 := core_lp volume hp1 hψn hGnm hψ hGm r0 hGp c0 c1
  have e1 : Tendsto (fun n => eLpNorm (phaseGrad (ψn n) (gn n) i - phaseGrad ψ g i) p volume)
      atTop (𝓝 0) := by
    refine tendsto_of_rpow hq0 (tendsto_sq c3 fun n => ?_)
    rw [lp_rpow hp hpt (hfm n), hfe]
    exact lp_comp_le hp1 (fun x => PG (ψn n) (opG (gn n)) x - PG ψ (opG g) x) i
  have e2 : Tendsto (fun n => slobodeckij σ p (phaseGrad (ψn n) (gn n) i - phaseGrad ψ g i))
      atTop (𝓝 0) := by
    rcases hσ0.eq_or_lt with h0 | h0
    · simp [slobodeckij, ← h0]
    haveI : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
    have hfr : (Module.finrank ℝ (E d) : ℝ) = d := by simp
    have hE : tot volume q (Module.finrank ℝ (E d) + σ * q) (opG g) ≠ ∞ := by
      rw [hfr]
      refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hcd ?_) (tot_opG_le hp1 hg)
      refine (ENNReal.sum_lt_top.2 fun j _ => ?_).ne
      rw [← slob_rpow h0 hp hpt (hg j)]
      exact ENNReal.rpow_lt_top_of_nonneg hq0.le (h2 j)
    have c2 : Tendsto (fun n => tot volume q (Module.finrank ℝ (E d) + σ * q)
        (fun x => opG (gn n) x - opG g x)) atTop (𝓝 0) := by
      rw [hfr]
      refine tendsto_sq (hsum fun j => tendsto_rpow hq0 (t2 j)) fun n => ?_
      simp only [opG_sub]
      refine (tot_opG_le hp1 (hdm n)).trans (le_of_eq ?_)
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [slob_rpow h0 hp hpt ((hgn n j).sub (hg j))]; rfl
    have c4 := core_conv volume hp1 (by positivity) hσ hψn hGnm hψ hGm rn r0 hGp hE c1 c2 c3
    rw [hfr] at c4
    refine tendsto_of_rpow hq0 (tendsto_sq c4 fun n => ?_)
    rw [slob_rpow h0 hp hpt (hfm n), hfe]
    exact tot_comp_le hp1 (fun x => PG (ψn n) (opG (gn n)) x - PG ψ (opG g) x) i
  simpa using e1.add e2

lemma phaseGrad_congr {ψ ψ' : E d → ℂ} {g g' : Fin d → E d → ℂ} (h1 : ψ =ᵐ[volume] ψ')
    (h2 : ∀ i, g i =ᵐ[volume] g' i) (i : Fin d) :
    phaseGrad ψ g i =ᵐ[volume] phaseGrad ψ' g' i := by
  filter_upwards [h1, h2 i] with x h3 h4
  simp only [phaseGrad, h3, h4]

theorem sufficiency (hd : 1 ≤ d) {s : ℝ} {p : ℝ≥0∞} (hs : 1 ≤ s) (hp : 1 ≤ p) (hpt : p ≠ ∞)
    (hsp : s < 1 + 1 / p.toReal) : PhaseGradContinuous d s p := by
  have hp1 : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]; exact (ENNReal.toReal_le_toReal (by simp) hpt).2 hp
  have hq0 : 0 < p.toReal := by linarith
  have hs2 : s < 2 := by
    have : 1 / p.toReal ≤ 1 := by rw [div_le_one hq0]; exact hp1
    linarith
  have hfl : ⌊s⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (by linarith)]; constructor <;> norm_num <;> linarith
  have hfl2 : ⌊s - 1⌋₊ = 0 := by rw [Nat.floor_eq_zero]; linarith
  have hfr2 : Int.fract (s - 1) = Int.fract s := by simp
  have hfrs : Int.fract s = s - 1 := by
    rw [← hfr2, Int.fract_eq_self]; constructor <;> linarith
  set σ := Int.fract s with hσd
  have hσ0 : 0 ≤ σ := Int.fract_nonneg s
  have hσ : σ * p.toReal < 1 := by
    rw [hfrs]
    have : s - 1 < 1 / p.toReal := by linarith
    rwa [lt_div_iff₀ hq0] at this
  have hN1 : ∀ {ψ : E d → ℂ} {g : Fin d → E d → ℂ}, IsWeakGrad ψ g → sobolevNorm s p ψ =
      eLpNorm ψ p volume + ∑ i, (eLpNorm (g i) p volume + slobodeckij σ p (g i)) := by
    intro ψ g h
    rw [sobolevNorm, hfl]; exact aux_one h
  have hN0 : ∀ f : E d → ℂ, sobolevNorm (s - 1) p f =
      eLpNorm f p volume + slobodeckij σ p f := by
    intro f
    rw [sobolevNorm, hfl2, hfr2]; rfl
  -- finiteness of the pieces
  have hfin : ∀ {ψ : E d → ℂ} {g : Fin d → E d → ℂ}, IsWeakGrad ψ g → sobolevNorm s p ψ < ∞ →
      (∀ i, eLpNorm (g i) p volume ≠ ∞) ∧ ∀ i, slobodeckij σ p (g i) ≠ ∞ := by
    intro ψ g h h'
    rw [hN1 h] at h'
    have h3 := fun i => ENNReal.sum_lt_top.1 (ENNReal.add_lt_top.1 h').2 i (Finset.mem_univ i)
    exact ⟨fun i => (ENNReal.add_lt_top.1 (h3 i)).1.ne, fun i => (ENNReal.add_lt_top.1 (h3 i)).2.ne⟩
  -- measurable representatives
  have hrep : ∀ {ψ : E d → ℂ} {g : Fin d → E d → ℂ}, IsWeakGrad ψ g →
      ∃ (ψ' : E d → ℂ) (g' : Fin d → E d → ℂ), Measurable ψ' ∧ (∀ i, Measurable (g' i)) ∧
        ψ =ᵐ[volume] ψ' ∧ ∀ i, g i =ᵐ[volume] g' i := by
    intro ψ g h
    exact ⟨h.1.aestronglyMeasurable.mk ψ, fun i => (h.2 i).1.aestronglyMeasurable.mk (g i),
      h.1.aestronglyMeasurable.stronglyMeasurable_mk.measurable,
      fun i => (h.2 i).1.aestronglyMeasurable.stronglyMeasurable_mk.measurable,
      h.1.aestronglyMeasurable.ae_eq_mk, fun i => (h.2 i).1.aestronglyMeasurable.ae_eq_mk⟩
  constructor
  · intro ψ g hW hψ i
    obtain ⟨h1, h2⟩ := hfin hW hψ
    obtain ⟨ψ', g', m1, m2, a1, a2⟩ := hrep hW
    rw [hN0, eLpNorm_congr_ae (phaseGrad_congr a1 a2 i), slob_congr (phaseGrad_congr a1 a2 i)]
    refine suff_fin_meas hd hp hpt hσ0 hσ m1 m2 (hW.congr a1 a2) (fun j => ?_) (fun j => ?_) i
    · rw [← eLpNorm_congr_ae (a2 j)]; exact h1 j
    · rw [← slob_congr (a2 j)]; exact h2 j
  · intro ψ g ψn gn hW hWn hψ _ hlim i
    obtain ⟨h1, h2⟩ := hfin hW hψ
    obtain ⟨ψ', g', m1, m2, a1, a2⟩ := hrep hW
    choose ψn' gn' mn1 mn2 an1 an2 using fun n => hrep (hWn n)
    simp only [hN0]
    have hcg : ∀ n, phaseGrad (ψn n) (gn n) i - phaseGrad ψ g i =ᵐ[volume]
        phaseGrad (ψn' n) (gn' n) i - phaseGrad ψ' g' i := fun n =>
      (phaseGrad_congr (an1 n) (an2 n) i).sub (phaseGrad_congr a1 a2 i)
    simp only [eLpNorm_congr_ae (hcg _), slob_congr (hcg _)]
    have hdiff := fun n => hN1 ((hWn n).sub hW)
    have hb1 : ∀ n j, eLpNorm (gn n j - g j) p volume + slobodeckij σ p (gn n j - g j) ≤
        sobolevNorm s p (ψn n - ψ) := by
      intro n j
      rw [hdiff n]
      refine le_trans ?_ le_add_self
      exact Finset.single_le_sum (f := fun j => eLpNorm ((gn n - g) j) p volume +
        slobodeckij σ p ((gn n - g) j)) (fun _ _ => zero_le) (Finset.mem_univ j)
    refine suff_conv_meas hd hp hpt hσ0 hσ m1 m2 (hW.congr a1 a2) mn1 mn2
      (fun n => (hWn n).congr (an1 n) (an2 n)) (fun j => ?_) (fun j => ?_) ?_ (fun j => ?_)
      (fun j => ?_) i
    · rw [← eLpNorm_congr_ae (a2 j)]; exact h1 j
    · rw [← slob_congr (a2 j)]; exact h2 j
    · refine tendsto_sq hlim fun n => ?_
      rw [← eLpNorm_congr_ae ((an1 n).sub a1), hdiff n]
      exact le_self_add
    · refine tendsto_sq hlim fun n => ?_
      rw [← eLpNorm_congr_ae ((an2 n j).sub (a2 j))]
      exact le_self_add.trans (hb1 n j)
    · refine tendsto_sq hlim fun n => ?_
      rw [← slob_congr ((an2 n j).sub (a2 j))]
      exact le_add_self.trans (hb1 n j)

end suff
