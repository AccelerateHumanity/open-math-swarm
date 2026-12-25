
lemma exists_small {c ε : ℝ≥0∞} (hc : c ≠ ∞) (hε : 0 < ε) : ∃ η : ℝ≥0∞, 0 < η ∧ c * η ≤ ε := by
  refine ⟨ε / (c + 1), ENNReal.div_pos hε.ne' (by simp [hc]), ?_⟩
  calc c * (ε / (c + 1)) ≤ (c + 1) * (ε / (c + 1)) := by gcongr; exact le_self_add
    _ ≤ ε := ENNReal.mul_div_le

section add
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
  [SecondCountableTopology V]

lemma lp_add_le {p : ℝ} (hp : 1 ≤ p) {f g : X → V} (hf : Measurable f) :
    ∫⁻ x, ‖f x + g x‖ₑ ^ p ∂μ ≤ 2 ^ p * (∫⁻ x, ‖f x‖ₑ ^ p ∂μ + ∫⁻ x, ‖g x‖ₑ ^ p ∂μ) := by
  have hp0 : 0 ≤ p := by linarith
  rw [← lintegral_add_left (by fun_prop), ← lintegral_const_mul' _ _ (two_rpow_ne_top p)]
  refine lintegral_mono fun x => ?_
  exact (ENNReal.rpow_le_rpow (enorm_add_le _ _) hp0).trans (add_rpow_le hp _ _)

lemma modN_add_le {p : ℝ} (hp : 1 ≤ p) {f g : X → V} (hf : Measurable f) (h : X) :
    modN μ p (fun x => f x + g x) h ≤ 2 ^ p * (modN μ p f h + modN μ p g h) := by
  unfold modN
  refine le_trans (le_of_eq ?_) (lp_add_le μ hp (f := fun x => f (x + h) - f x)
    (g := fun x => g (x + h) - g x) (by fun_prop))
  congr 1; ext x; rw [add_sub_add_comm]

lemma modN_le {p : ℝ} (hp : 1 ≤ p) {f : X → V} (hf : Measurable f) (h : X) :
    modN μ p f h ≤ 2 ^ p * 2 * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  unfold modN
  have h1 := lp_add_le μ hp (f := fun x => f (x + h)) (g := fun x => - f x) (by fun_prop)
  have h2 : ∫⁻ x, ‖f (x + h)‖ₑ ^ p ∂μ = ∫⁻ x, ‖f x‖ₑ ^ p ∂μ :=
    lintegral_add_right_eq_self (fun x => ‖f x‖ₑ ^ p) h
  simp only [h2, enorm_neg, ← sub_eq_add_neg] at h1
  refine h1.trans (le_of_eq ?_)
  ring

/-- Full energy. -/
noncomputable def tot (p b : ℝ) (f : X → V) : ℝ≥0∞ := ∫⁻ h, ‖h‖ₑ ^ (-b) * modN μ p f h ∂μ

lemma energy_le_tot (p b r : ℝ) (f : X → V) : energy μ p b r f ≤ tot μ p b f :=
  setLIntegral_le_lintegral _ _

lemma tot_add_le {p b : ℝ} (hp : 1 ≤ p) {f g : X → V} (hf : Measurable f) :
    tot μ p b (fun x => f x + g x) ≤ 2 ^ p * (tot μ p b f + tot μ p b g) := by
  unfold tot
  have hm := measurable_modN (p := p) μ hf
  rw [← lintegral_add_left (by fun_prop), ← lintegral_const_mul' _ _ (two_rpow_ne_top p)]
  refine lintegral_mono fun x => ?_
  refine (mul_le_mul_right (modN_add_le μ hp hf x) _).trans (le_of_eq ?_)
  ring

lemma lp_self {p : ℝ} (hp : 1 ≤ p) (f : X → V) : ∫⁻ x, ‖f x - f x‖ₑ ^ p ∂μ = 0 := by
  simp [show 0 < p by linarith]

lemma tot_self {p b : ℝ} (hp : 1 ≤ p) (f : X → V) : tot μ p b (fun x => f x - f x) = 0 := by
  simp [tot, modN, show 0 < p by linarith]

lemma energy_add_le {p b r : ℝ} (hp : 1 ≤ p) {f g : X → V} (hf : Measurable f) :
    energy μ p b r (fun x => f x + g x) ≤ 2 ^ p * (energy μ p b r f + energy μ p b r g) := by
  unfold energy
  have hm := measurable_modN (p := p) μ hf
  rw [← lintegral_add_left (by fun_prop), ← lintegral_const_mul' _ _ (two_rpow_ne_top p)]
  refine lintegral_mono fun x => ?_
  refine (mul_le_mul_right (modN_add_le μ hp hf x) _).trans (le_of_eq ?_)
  ring

lemma far_const {b r : ℝ} (hb : (Module.finrank ℝ X : ℝ) < b) (hr : 0 < r) :
    ∫⁻ h in (ball (0 : X) r)ᶜ, ‖h‖ₑ ^ (-b) ∂μ ≠ ∞ := by
  have hb0 : 0 < b := lt_of_le_of_lt (by positivity) hb
  have h1 := finite_integral_one_add_norm (μ := μ) (E := X) hb
  have hc : ENNReal.ofReal ((r / (1 + r)) ^ (-b)) ≠ ∞ := ENNReal.ofReal_ne_top
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hc h1.ne) ?_
  rw [← lintegral_const_mul' _ _ hc]
  refine (setLIntegral_mono' measurableSet_ball.compl fun h hh => ?_).trans
    (setLIntegral_le_lintegral _ _)
  have hh' : r ≤ ‖h‖ := by simpa using hh
  have hpos : 0 < ‖h‖ := hr.trans_le hh'
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos hpos, ← ENNReal.ofReal_mul (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

lemma tot_le {p b r : ℝ} (hp : 1 ≤ p) {f : X → V} (hf : Measurable f) :
    tot μ p b f ≤ energy μ p b r f +
      (∫⁻ h in (ball (0 : X) r)ᶜ, ‖h‖ₑ ^ (-b) ∂μ) * (2 ^ p * 2 * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ) := by
  unfold tot energy
  rw [← lintegral_add_compl _ (measurableSet_ball (x := (0 : X)) (ε := r))]
  gcongr
  rw [← lintegral_mul_const _ (by fun_prop)]
  exact lintegral_mono fun h => mul_le_mul_right (modN_le μ hp hf h) _

end add

lemma energy_tendsto {p b : ℝ} {G : X → X →L[ℝ] ℂ} [Nontrivial X]
    (hE : energy μ p b (rr 0) G ≠ ∞) :
    Tendsto (fun k => energy μ p b (rr k) G) atTop (𝓝 0) := by
  set Φ : X → ℝ≥0∞ := (ball (0 : X) (rr 0)).indicator fun h => ‖h‖ₑ ^ (-b) * modN μ p G h with hΦ
  have h1 : ∫⁻ h, Φ h ∂μ ≠ ∞ := by
    rw [hΦ, lintegral_indicator measurableSet_ball]; exact hE
  have h2 : Tendsto (μ ∘ fun k : ℕ => ball (0 : X) (rr k)) atTop (𝓝 0) := by
    have h3 : ∀ k, (μ ∘ fun k : ℕ => ball (0 : X) (rr k)) k =
        (2⁻¹ ^ Module.finrank ℝ X) ^ k * μ (ball 0 1) := fun k => ball_rr μ k
    have h4 : (2⁻¹ : ℝ≥0∞) ^ Module.finrank ℝ X < 1 :=
      pow_lt_one₀ zero_le (by simp) Module.finrank_pos.ne'
    have h5 := ENNReal.Tendsto.mul_const (b := μ (ball (0 : X) 1))
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one h4) (Or.inr measure_ball_lt_top.ne)
    rw [zero_mul] at h5
    exact h5.congr fun k => (h3 k).symm
  have h6 := tendsto_setLIntegral_zero h1 h2
  refine h6.congr fun k => ?_
  refine setLIntegral_congr_fun measurableSet_ball fun h hh => ?_
  exact Set.indicator_of_mem (ball_subset_ball (rr_anti (Nat.zero_le k)) hh) _

lemma TT_anti (p a : ℝ) (ψ : X → ℂ) (G : X → X →L[ℝ] ℂ) : Antitone (TT μ p a ψ G) := by
  intro K κ hK
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hK
  unfold TT
  simp only [add_assoc]
  exact ENNReal.tsum_comp_le_tsum_of_injective (add_right_injective i)
    (fun j : ℕ => ((2 : ℝ≥0∞) ^ a) ^ (K + j) * massU μ p ψ G (rr (K + j)))

/-- Uniform smallness of the fine scales along a convergent sequence. -/
lemma fine_scales [Nontrivial X] {p a : ℝ} (hp : 1 ≤ p) (ha0 : 0 < a) (ha : a < 1)
    {ψ : ℕ → X → ℂ} {G : ℕ → X → X →L[ℝ] ℂ} {G' : X → X →L[ℝ] ℂ}
    (hψ : ∀ n, Measurable (ψ n)) (hG : ∀ n, Measurable (G n)) (hG' : Measurable G')
    (hR : ∀ n, Rem μ (ψ n) (G n)) (hGp : ∫⁻ x, ‖G' x‖ₑ ^ p ∂μ ≠ ∞)
    (hE : energy μ p (Module.finrank ℝ X + a) (rr 0) G' ≠ ∞)
    (h1 : Tendsto (fun n => ∫⁻ x, ‖G n x - G' x‖ₑ ^ p ∂μ) atTop (𝓝 0))
    (h2 : Tendsto (fun n => tot μ p (Module.finrank ℝ X + a) (fun x => G n x - G' x)) atTop (𝓝 0))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ κ : ℕ, ∀ᶠ n in atTop,
      energy μ p (Module.finrank ℝ X + a) (rr κ) (PG (ψ n) (G n)) ≤ ε := by
  obtain ⟨q, C, hC, hT⟩ := T_bounds (X := X) μ p a hp ha0 ha
  obtain ⟨C', hC', hnear⟩ := near (X := X) μ p a hp ha0 ha
  set b : ℝ := Module.finrank ℝ X + a with hb
  set c2 : ℝ≥0∞ := 2 ^ p with hc2
  have hc2t : c2 ≠ ∞ := two_rpow_ne_top p
  set d1 : ℕ → ℝ≥0∞ := fun n => ∫⁻ x, ‖G n x - G' x‖ₑ ^ p ∂μ with hd1
  set d2 : ℕ → ℝ≥0∞ := fun n => tot μ p b (fun x => G n x - G' x) with hd2
  set Gp := ∫⁻ x, ‖G' x‖ₑ ^ p ∂μ with hGpd
  have hGn : ∀ n, ∫⁻ x, ‖G n x‖ₑ ^ p ∂μ ≤ c2 * (d1 n + Gp) := fun n => by
    have := lp_add_le μ hp (f := fun x => G n x - G' x) (g := G') (by fun_prop)
    simpa using this
  have hEn : ∀ n k, energy μ p b (rr k) (G n) ≤ c2 * (d2 n + energy μ p b (rr k) G') :=
    fun n k => by
    have := energy_add_le μ (b := b) (r := rr k) hp (f := fun x => G n x - G' x) (g := G')
      (by fun_prop)
    simp only [sub_add_cancel] at this
    refine this.trans ?_
    gcongr
    exact energy_le_tot μ _ _ _ _
  have hE' := energy_tendsto μ hE
  set L : ℕ → ℝ≥0∞ := fun K => limsup (fun n => TT μ p a (ψ n) (G n) K) atTop with hL
  have hLanti : Antitone L := fun i j hij =>
    limsup_le_limsup (Eventually.of_forall fun n => TT_anti μ p a (ψ n) (G n) hij)
  have hL0 : L 0 ≠ ∞ := by
    have hd1' : ∀ᶠ n in atTop, d1 n ≤ 1 := (ENNReal.tendsto_nhds_zero.1 h1) 1 one_pos
    have hd2' : ∀ᶠ n in atTop, d2 n ≤ 1 := (ENNReal.tendsto_nhds_zero.1 h2) 1 one_pos
    have hBt : C * (c2 * (1 + Gp) + c2 * (1 + energy μ p b (rr 0) G')) ≠ ∞ := by
      refine ENNReal.mul_ne_top hC (ENNReal.add_ne_top.2 ⟨?_, ?_⟩) <;>
      refine ENNReal.mul_ne_top hc2t (ENNReal.add_ne_top.2 ⟨by simp, by assumption⟩)
    refine ne_top_of_le_ne_top hBt (limsup_le_of_le (by isBoundedDefault) ?_)
    filter_upwards [hd1', hd2'] with n hn1 hn2
    have h3 : ∫⁻ x, ‖G n x‖ₑ ^ p ∂μ ≤ c2 * (1 + Gp) := (hGn n).trans (by gcongr)
    have h4 : energy μ p b (rr 0) (G n) ≤ c2 * (1 + energy μ p b (rr 0) G') :=
      (hEn n 0).trans (by gcongr)
    refine ((hT (ψ n) (G n) (hψ n) (hG n) (hR n)).2 ?_).trans (by gcongr)
    exact ne_top_of_le_ne_top
      (ENNReal.mul_ne_top hc2t (ENNReal.add_ne_top.2 ⟨by simp, hGp⟩)) h3
  have hLrec : ∀ K, L (K + q) ≤ C * (c2 * energy μ p b (rr K) G') + 2⁻¹ * L K := by
    intro K
    have h3 : Tendsto (fun n => C * (c2 * d2 n)) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul h2 (Or.inr hc2t))
        (Or.inr hC)
      simpa using this
    calc L (K + q) ≤ limsup ((fun n => C * (c2 * d2 n)) +
          (fun n => C * (c2 * energy μ p b (rr K) G') + 2⁻¹ * TT μ p a (ψ n) (G n) K)) atTop := by
          refine limsup_le_limsup (Eventually.of_forall fun n => ?_)
          refine ((hT (ψ n) (G n) (hψ n) (hG n) (hR n)).1 K).trans ?_
          rw [Pi.add_apply, ← add_assoc, ← mul_add, ← mul_add]
          gcongr
          exact hEn n K
      _ = _ := by
          rw [ENNReal.limsup_add_of_left_tendsto_zero h3,
            limsup_const_add _ _ _ (by isBoundedDefault) (by isBoundedDefault),
            ENNReal.limsup_const_mul_of_ne_top (by simp)]
  have hLt := tendsto_atTop_iInf hLanti
  have hV0 : ⨅ K, L K = 0 := by
    have hVt : ⨅ K, L K ≠ ∞ := ((iInf_le L 0).trans_lt hL0.lt_top).ne
    have hVle : ⨅ K, L K ≤ 0 + 2⁻¹ * ⨅ K, L K := by
      have h4 : Tendsto (fun K => C * (c2 * energy μ p b (rr K) G')) atTop (𝓝 0) := by
        have := ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul hE' (Or.inr hc2t))
          (Or.inr hC)
        simpa using this
      exact le_of_tendsto_of_tendsto (hLt.comp (tendsto_add_atTop_nat q))
        (h4.add (ENNReal.Tendsto.const_mul hLt (Or.inr (by simp)))) (Eventually.of_forall hLrec)
    simpa using half_absorb hVt hVle
  -- choice of the parameters
  obtain ⟨η, hη, hηε⟩ := exists_small (c := C' * (c2 * 2 + 1 + 1))
    (ENNReal.mul_ne_top hC' (by finiteness)) hε
  obtain ⟨K, hK⟩ : ∃ K, L K < η := by
    rw [hV0] at hLt
    exact (hLt.eventually (gt_mem_nhds hη)).exists
  have hTK : ∀ᶠ n in atTop, TT μ p a (ψ n) (G n) K < η := eventually_lt_of_limsup_lt hK
  have hD1 : (2 : ℝ≥0∞) ^ (a - p) < 1 := by
    rw [show a - p = -(p - a) by ring, ENNReal.rpow_neg]
    exact ENNReal.inv_lt_one.2 (one_lt_two_rpow (by linarith))
  have hQ : Tendsto (fun κ : ℕ => c2 ^ K * ((2 : ℝ≥0∞) ^ (a - p)) ^ κ * (c2 * (1 + Gp))) atTop
      (𝓝 0) := by
    have := ENNReal.Tendsto.mul_const (b := c2 * (1 + Gp)) (ENNReal.Tendsto.const_mul (a := c2 ^ K)
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hD1) (Or.inr (ENNReal.pow_ne_top hc2t)))
      (Or.inr (ENNReal.mul_ne_top hc2t (ENNReal.add_ne_top.2 ⟨by simp, hGp⟩)))
    simpa using this
  obtain ⟨κ, ⟨hκ1, hκ2⟩, hκK⟩ := (((ENNReal.tendsto_nhds_zero.1 hQ η hη).and
    (ENNReal.tendsto_nhds_zero.1 hE' η hη)).and (eventually_ge_atTop K)).exists
  refine ⟨κ, ?_⟩
  filter_upwards [hTK, (ENNReal.tendsto_nhds_zero.1 h1) 1 one_pos,
    (ENNReal.tendsto_nhds_zero.1 h2) η hη] with n hn1 hn2 hn3
  refine ((hnear (ψ n) (G n) (hψ n) (hG n) (hR n) K κ hκK).trans ?_).trans hηε
  rw [mul_assoc C']
  refine mul_le_mul' le_rfl ?_
  calc _ ≤ c2 * (η + η) + η + η := by
        refine add_le_add (add_le_add ?_ hn1.le) ?_
        · exact (hEn n κ).trans (by gcongr)
        · refine le_trans ?_ hκ1
          gcongr
          exact (hGn n).trans (by gcongr)
    _ = _ := by ring

theorem core_conv [Nontrivial X] {p a : ℝ} (hp : 1 ≤ p) (ha0 : 0 < a) (ha : a < 1)
    {ψ : ℕ → X → ℂ} {G : ℕ → X → X →L[ℝ] ℂ} {ψ' : X → ℂ} {G' : X → X →L[ℝ] ℂ}
    (hψ : ∀ n, Measurable (ψ n)) (hG : ∀ n, Measurable (G n)) (hψ' : Measurable ψ')
    (hG' : Measurable G')
    (hR : ∀ n, Rem μ (ψ n) (G n)) (hR' : Rem μ ψ' G') (hGp : ∫⁻ x, ‖G' x‖ₑ ^ p ∂μ ≠ ∞)
    (hE : tot μ p (Module.finrank ℝ X + a) G' ≠ ∞)
    (h1 : Tendsto (fun n => ∫⁻ x, ‖G n x - G' x‖ₑ ^ p ∂μ) atTop (𝓝 0))
    (h2 : Tendsto (fun n => tot μ p (Module.finrank ℝ X + a) (fun x => G n x - G' x)) atTop (𝓝 0))
    (h3 : Tendsto (fun n => ∫⁻ x, ‖PG (ψ n) (G n) x - PG ψ' G' x‖ₑ ^ p ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => tot μ p (Module.finrank ℝ X + a)
      (fun x => PG (ψ n) (G n) x - PG ψ' G' x)) atTop (𝓝 0) := by
  set b : ℝ := Module.finrank ℝ X + a with hb
  have hE0 : energy μ p b (rr 0) G' ≠ ∞ := ne_top_of_le_ne_top hE (energy_le_tot μ _ _ _ _)
  have hc2t : (2 : ℝ≥0∞) ^ p ≠ ∞ := two_rpow_ne_top p
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨η, hη, hηε⟩ := exists_small (c := 2 ^ p * 2 + 1) (by finiteness) hε
  obtain ⟨κ1, hκ1⟩ := fine_scales μ hp ha0 ha hψ hG hG' hR hGp hE0 h1 h2 hη
  obtain ⟨κ2, hκ2⟩ := fine_scales μ hp ha0 ha (ψ := fun _ => ψ') (G := fun _ => G') (G' := G')
    (fun _ => hψ') (fun _ => hG') hG' (fun _ => hR') hGp hE0
    (by simpa only [lp_self μ hp] using tendsto_const_nhds)
    (by simpa only [tot_self μ hp] using tendsto_const_nhds) hη
  obtain ⟨_, hκ2⟩ := hκ2.exists
  set κ := max κ1 κ2 with hκ
  have hfar : (∫⁻ h in (ball (0 : X) (rr κ))ᶜ, ‖h‖ₑ ^ (-b) ∂μ) * (2 ^ p * 2) ≠ ∞ :=
    ENNReal.mul_ne_top (far_const μ (by linarith) (rr_pos κ)) (by finiteness)
  obtain ⟨θ, hθ, hθη⟩ := exists_small hfar hη
  filter_upwards [hκ1, (ENNReal.tendsto_nhds_zero.1 h3) θ hθ] with n hn1 hn2
  have m1 := measurable_PG (hψ n) (hG n)
  have m2 := measurable_PG hψ' hG'
  refine le_trans ?_ hηε
  refine (tot_le μ (r := rr κ) hp (m1.sub m2)).trans ?_
  rw [add_mul, one_mul]
  refine add_le_add ?_ ?_
  · have h4 := energy_add_le μ (b := b) (r := rr κ) hp (f := PG (ψ n) (G n))
      (g := fun x => - PG ψ' G' x) m1
    have h5 : energy μ p b (rr κ) (fun x => - PG ψ' G' x) = energy μ p b (rr κ) (PG ψ' G') := by
      unfold energy modN
      congr 1; ext h; congr 2; ext x
      rw [← neg_sub_neg, neg_neg, neg_neg, ← enorm_neg]; congr 2; abel
    simp only [← sub_eq_add_neg] at h4
    rw [h5] at h4
    refine h4.trans ?_
    rw [mul_assoc]
    gcongr
    calc _ ≤ η + η := add_le_add ((energy_mono μ p b _ (le_max_left _ _)).trans hn1)
          ((energy_mono μ p b _ (le_max_right _ _)).trans hκ2)
      _ = _ := by ring
  · refine le_trans ?_ hθη
    rw [mul_assoc (∫⁻ h in _, _ ∂μ)]
    gcongr
    exact hn2
