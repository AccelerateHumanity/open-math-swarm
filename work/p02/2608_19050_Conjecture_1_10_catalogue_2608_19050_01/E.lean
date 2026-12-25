
/-! ### One step of the potential, integrated over the next number -/

section Step
variable {k : ℕ} {a : ℕ → ℕ}

lemma gap_integral {l r p q : ℝ} (hl : 0 ≤ l) (hr : r ≤ 1) (hlr : l < r) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∫⁻ z, (if l < z ∧ z < r then
      ENNReal.ofReal (G p q / (r - l) - p / (z - l) - q / (r - z)) else 0) ∂unif = 1 := by
  have hw : 0 < r - l := sub_pos.2 hlr
  obtain ⟨hG0, hG1⟩ := G_ex hp hq
  let f : ℝ → ℝ := fun z => (r-l)⁻¹ * ph (G p q) p q ((r-l)⁻¹ * z + (-(r-l)⁻¹ * l))
  have hfi : IntervalIntegrable f volume l r := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hlr.le]
    refine Measure.integrableOn_of_bounded (M := (r-l)⁻¹ * G p q) (by simp)
      (((ph_meas _ _ _).comp (by fun_prop)).const_mul _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have e : (r-l)⁻¹ * x + (-(r-l)⁻¹ * l) = (x - l)/(r-l) := by ring
    rw [Real.norm_of_nonneg (mul_nonneg (inv_pos.2 hw).le (ph_nonneg _ _ _ _))]
    refine mul_le_mul_of_nonneg_left (ph_le hG0.le hp hq ?_ ?_) (inv_pos.2 hw).le
    · rw [e]; exact div_nonneg (by linarith [hx.1]) hw.le
    · rw [e, div_le_one hw]; linarith [hx.2]
  have hval : ∫ z in l..r, f z = 1 := by
    simp only [f]
    rw [intervalIntegral.integral_const_mul]
    have := intervalIntegral.mul_integral_comp_mul_add (a := l) (b := r)
      (f := ph (G p q) p q) (r-l)⁻¹ (-(r-l)⁻¹ * l)
    rw [this, show (r-l)⁻¹ * l + -(r-l)⁻¹ * l = 0 by ring,
      show (r-l)⁻¹ * r + -(r-l)⁻¹ * l = 1 by field_simp; ring]
    exact hG1
  have step : ∀ z, (if l < z ∧ z < r then
      ENNReal.ofReal (G p q / (r - l) - p / (z - l) - q / (r - z)) else 0) =
      (Ioo l r).indicator (fun z => ENNReal.ofReal (f z)) z := by
    intro z
    by_cases h : l < z ∧ z < r
    · rw [ite_eq_left h, indicator_of_mem (show z ∈ Ioo l r from h)]
      have h1 := sub_pos.2 h.1
      have h2 := sub_pos.2 h.2
      simp only [f, ph]
      rw [mul_max_of_nonneg _ _ (inv_pos.2 hw).le, mul_zero, ENNReal.ofReal_max, ENNReal.ofReal_zero,
        max_eq_left zero_le]
      congr 1
      have e : (r-l)⁻¹ * z + (-(r-l)⁻¹ * l) = (z - l)/(r-l) := by ring
      have e2 : 1 - (z - l)/(r-l) = (r - z)/(r-l) := by field_simp; ring
      rw [e, e2]; field_simp
    · rw [ite_eq_right h, indicator_of_notMem (show z ∉ Ioo l r from h)]
  simp_rw [step]
  rw [lintegral_indicator measurableSet_Ioo, unif, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.2 (show Ioo l r ⊆ Icc 0 1 from fun x hx => ⟨hl.trans hx.1.le, hx.2.le.trans hr⟩),
    restrict_Ioo_eq_restrict_Ioc]
  rw [← ofReal_integral_eq_lintegral_ofReal, ← intervalIntegral.integral_of_le hlr.le, hval, ENNReal.ofReal_one]
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hlr.le).1 hfi
  · exact Filter.Eventually.of_forall fun z => mul_nonneg (inv_pos.2 hw).le (ph_nonneg _ _ _ _)

variable (k a) in
open Classical in
/-- positive part of the decrease of the potential if the number `z` is selected -/
noncomputable def gain (j : ℕ) (ξ : ℕ → ℝ) (z : ℝ) : ℝ≥0∞ :=
  if Valid k a (j+1) (Function.update ξ (a j) z) then
    ENNReal.ofReal (V k a j ξ - V k a (j+1) (Function.update ξ (a j) z)) else 0

lemma gain_int (h : Word k a) {j : ℕ} (hj : j < k) {ξ : ℕ → ℝ} (hξ : Valid k a j ξ) :
    ∫⁻ z, gain k a j ξ z ∂unif = 1 := by
  obtain ⟨v0, hv, w0, hw, p, q, hp, hq, hlt, hs⟩ := V_step h hj
  have hs := hs ξ hξ
  have mono : ∀ x ∈ bd k a j, ∀ y ∈ bd k a j, x ≤ y → ξ x ≤ ξ y := by
    intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (hξ.2.2 x hx y hy hlt).le
  have b0 : 0 ∈ bd k a j := by simp [bd, sel]
  have b1 : k+1 ∈ bd k a j := by simp [bd]
  have hwk : w0 ≤ k+1 := by
    rcases Finset.mem_insert.1 hw with e | e
    · exact e.le
    · exact (sel_lt h hj.le e).le
  rw [← gap_integral (l := ξ v0) (r := ξ w0) (p := p) (q := q)
    (by have := mono 0 b0 v0 hv (Nat.zero_le _); rwa [hξ.1] at this)
    (by have := mono w0 hw _ b1 hwk; rwa [hξ.2.1] at this)
    (hξ.2.2 _ hv _ hw hlt) hp hq]
  refine lintegral_congr fun z => ?_
  unfold gain
  by_cases hc : ξ v0 < z ∧ z < ξ w0
  · rw [ite_eq_left hc, ite_eq_left ((hs z).1.2 hc), (hs z).2]
  · rw [ite_eq_right hc, ite_eq_right (fun e => hc ((hs z).1.1 e))]

lemma upd_meas (A : ℕ) : Measurable fun x : (ℕ → ℝ) × ℝ => Function.update x.1 A x.2 := by
  rw [measurable_pi_iff]
  intro v
  by_cases h : v = A
  · subst h; simp only [Function.update_self]; exact measurable_snd
  · simp only [Function.update_of_ne h]; exact (measurable_pi_apply v).comp measurable_fst

lemma gain_meas (j : ℕ) : Measurable fun x : (ℕ → ℝ) × ℝ => gain k a j x.1 x.2 := by
  unfold gain
  refine Measurable.ite ((upd_meas (a j)) (Valid_meas (j+1))) ?_ measurable_const
  exact (((V_meas j).comp measurable_fst).sub ((V_meas (j+1)).comp (upd_meas (a j)))).ennreal_ofReal

end Step

/-! ### Independence of the next number -/

lemma hist_factor {α : Type*} [MeasurableSpace α] [Nonempty α] [StandardBorelSpace α] {t : ℕ} {Y : (ℕ → ℝ) → α}
    (hY : Measurable[history t] Y) :
    ∃ g : (Fin t → ℝ) → α, Measurable g ∧ Y = g ∘ fun ω i => ω i :=
  hY.exists_eq_measurable_comp

lemma fresh {α : Type*} [MeasurableSpace α] {t : ℕ} {Y : (ℕ → ℝ) → α}
    (hY : Measurable[history t] Y) {f : α × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f (Y ω, ω t) ∂streamLaw = ∫⁻ ω, ∫⁻ z, f (Y ω, z) ∂unif ∂streamLaw := by
  have hY' : Measurable Y := hY.mono (history.le t) le_rfl
  have hind : iIndepFun (fun (i : ℕ) (ω : ℕ → ℝ) => ω i) streamLaw :=
    iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  have h1 : IndepFun (fun (ω : ℕ → ℝ) (i : Fin t) => ω i) (fun ω : ℕ → ℝ => ω t) streamLaw := by
    have h2 := hind.indepFun_finset (Finset.range t) {t} (by simp) (fun i => measurable_pi_apply i)
    exact h2.comp (φ := fun (x : Finset.range t → ℝ) (i : Fin t) => x ⟨i, Finset.mem_range.2 i.2⟩)
      (ψ := fun (x : ({t} : Finset ℕ) → ℝ) => x ⟨t, Finset.mem_singleton_self t⟩)
      (by fun_prop) (by fun_prop)
  have h3 : IndepFun Y (fun ω : ℕ → ℝ => ω t) streamLaw := by
    rw [IndepFun_iff_Indep] at h1 ⊢
    exact indep_of_indep_of_le_left h1 hY.comap_le
  have hmt : Measurable fun ω : ℕ → ℝ => ω t := measurable_pi_apply t
  have h4 := (indepFun_iff_map_prod_eq_prod_map_map hY'.aemeasurable hmt.aemeasurable).1 h3
  have h5 : streamLaw.map (fun ω : ℕ → ℝ => ω t) = unif :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => unif) t).map_eq
  rw [h5] at h4
  rw [← lintegral_map hf (hY'.prodMk hmt), h4, lintegral_prod _ hf.aemeasurable,
    lintegral_map hf.lintegral_prod_right' hY']

lemma coord_meas {t s : ℕ} (h : s < t) : Measurable[history t] fun ω : ℕ → ℝ => ω s :=
  (measurable_pi_apply (⟨s, h⟩ : Fin t)).comp (comap_measurable (fun (ω : ℕ → ℝ) (i : Fin t) => ω i))

lemma stream_mem : ∀ᵐ ω ∂streamLaw, ∀ i, 0 < ω i ∧ ω i < 1 := by
  rw [ae_all_iff]
  intro i
  have h : ∀ᵐ z ∂unif, 0 < z ∧ z < 1 := by
    unfold unif
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => unif) i).quasiMeasurePreserving.ae h

end Swarm
