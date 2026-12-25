
/-- Weighted sum of sublevel masses. -/
noncomputable def TT (p a : ℝ) (ψ : X → ℂ) (G : X → X →L[ℝ] ℂ) (K : ℕ) : ℝ≥0∞ :=
  ∑' j : ℕ, ((2 : ℝ≥0∞) ^ a) ^ (K + j) * massU μ p ψ G (rr (K + j))

lemma massU_le (p : ℝ) (ψ : X → ℂ) (G : X → X →L[ℝ] ℂ) (u : ℝ) :
    massU μ p ψ G u ≤ ∫⁻ x, ‖G x‖ₑ ^ p ∂μ :=
  lintegral_mono fun _ => Set.indicator_le_self _ _ _

lemma energy_mono {V : Type*} [NormedAddCommGroup V] (p b : ℝ) (f : X → V) {i j : ℕ}
    (h : i ≤ j) : energy μ p b (rr j) f ≤ energy μ p b (rr i) f :=
  lintegral_mono_set (ball_subset_ball (rr_anti h))

lemma half_absorb {S P : ℝ≥0∞} (hS : S ≠ ∞) (h : S ≤ P + 2⁻¹ * S) : S ≤ 2 * P := by
  have h1 : S = 2⁻¹ * S + 2⁻¹ * S := by
    rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  have h2 : 2⁻¹ * S ≠ ∞ := ENNReal.mul_ne_top (by simp) hS
  have h3 : 2⁻¹ * S ≤ P := by
    have : 2⁻¹ * S + 2⁻¹ * S ≤ P + 2⁻¹ * S := by rw [← h1]; exact h
    exact (ENNReal.add_le_add_iff_right h2).1 this
  calc S = 2⁻¹ * S + 2⁻¹ * S := h1
    _ ≤ P + P := add_le_add h3 h3
    _ = 2 * P := by ring

lemma T_bounds (p a : ℝ) (hp : 1 ≤ p) (ha0 : 0 < a) (ha : a < 1) :
    ∃ q : ℕ, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (ψ : X → ℂ) (G : X → X →L[ℝ] ℂ), Measurable ψ →
      Measurable G → Rem μ ψ G →
      (∀ K, TT μ p a ψ G (K + q) ≤
        C * energy μ p (Module.finrank ℝ X + a) (rr K) G + 2⁻¹ * TT μ p a ψ G K) ∧
      (∫⁻ x, ‖G x‖ₑ ^ p ∂μ ≠ ∞ → TT μ p a ψ G 0 ≤
        C * (∫⁻ x, ‖G x‖ₑ ^ p ∂μ + energy μ p (Module.finrank ℝ X + a) (rr 0) G)) := by
  obtain ⟨q, C, hC, hrec⟩ := recursion_weighted (X := X) μ p a hp ha0.le ha
  set b : ℝ := Module.finrank ℝ X + a with hbdef
  have hb0 : 0 < b := by positivity
  have hb : (Module.finrank ℝ X : ℝ) ≤ b := by linarith
  set A : ℝ≥0∞ := 2 ^ a with hA
  have hAt : A ≠ ∞ := two_rpow_ne_top a
  set C1 : ℝ≥0∞ := C * (2 * geo (2 ^ b)) with hC1
  have hC1t : C1 ≠ ∞ := ENNReal.mul_ne_top hC
    (ENNReal.mul_ne_top (by simp) (geo_ne_top (one_lt_two_rpow hb0)))
  set C2 : ℝ≥0∞ := ∑ k ∈ Finset.range q, A ^ k with hC2
  have hC2t : C2 ≠ ∞ := (ENNReal.sum_lt_top.2 fun k _ => (ENNReal.pow_ne_top hAt).lt_top).ne
  refine ⟨q, 2 * (C1 + C2), ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.2 ⟨hC1t, hC2t⟩), ?_⟩
  intro ψ G hψ hG hR
  have hrec := hrec ψ G hψ hG hR
  have hosc : ∀ K, ∑' j : ℕ, C * (((2 : ℝ≥0∞) ^ b) ^ (K + j + 1) * osc μ p G (rr (K + j + 1))) ≤
      C1 * energy μ p b (rr K) G := by
    intro K
    rw [ENNReal.tsum_mul_left, hC1, mul_assoc]
    gcongr
    have h := osc_sum μ hp hb0 hb hG (K + 1)
    simp only [show ∀ j, K + 1 + j = K + j + 1 from fun j => by ring] at h
    refine h.trans ?_
    gcongr
    exact energy_mono μ p b G (by omega)
  constructor
  · intro K
    calc TT μ p a ψ G (K + q) = ∑' j : ℕ, A ^ (K + j + q) * massU μ p ψ G (rr (K + j + q)) := by
          unfold TT
          congr 1; ext j
          rw [show K + q + j = K + j + q by ring]
      _ ≤ ∑' j : ℕ, (C * (((2 : ℝ≥0∞) ^ b) ^ (K + j + 1) * osc μ p G (rr (K + j + 1))) +
          2⁻¹ * (A ^ (K + j) * massU μ p ψ G (rr (K + j)))) :=
          ENNReal.tsum_le_tsum fun j => hrec (K + j)
      _ ≤ C1 * energy μ p b (rr K) G + 2⁻¹ * TT μ p a ψ G K := by
          rw [ENNReal.tsum_add, ENNReal.tsum_mul_left (a := 2⁻¹)]
          exact add_le_add (hosc K) le_rfl
      _ ≤ _ := by
          gcongr
          calc C1 ≤ C1 + C2 := le_self_add
            _ ≤ 2 * (C1 + C2) := le_mul_of_one_le_left zero_le (by norm_num)
  · intro hGp
    set Gp := ∫⁻ x, ‖G x‖ₑ ^ p ∂μ with hGpdef
    set E := energy μ p b (rr 0) G
    refine ENNReal.tsum_le_of_sum_range_le fun m => ?_
    simp only [zero_add]
    set t : ℕ → ℝ≥0∞ := fun k => A ^ k * massU μ p ψ G (rr k) with ht
    have htt : ∀ k, t k ≤ A ^ k * Gp := fun k => mul_le_mul_right (massU_le μ p ψ G _) _
    have hS : ∑ k ∈ Finset.range m, t k ≠ ∞ :=
      (ENNReal.sum_lt_top.2 fun k _ => ((htt k).trans_lt
        (ENNReal.mul_lt_top (ENNReal.pow_ne_top hAt).lt_top hGp.lt_top))).ne
    have h1 : ∑ k ∈ Finset.range m, t k ≤ (C2 * Gp + C1 * E) + 2⁻¹ * ∑ k ∈ Finset.range m, t k := by
      calc ∑ k ∈ Finset.range m, t k ≤ ∑ k ∈ Finset.range (q + m), t k :=
            Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
        _ = ∑ k ∈ Finset.range q, t k + ∑ k ∈ Finset.range m, t (q + k) :=
            Finset.sum_range_add _ _ _
        _ ≤ C2 * Gp + ∑ k ∈ Finset.range m,
            (C * (((2 : ℝ≥0∞) ^ b) ^ (0 + k + 1) * osc μ p G (rr (0 + k + 1))) + 2⁻¹ * t k) := by
            refine add_le_add ?_ (Finset.sum_le_sum fun k _ => ?_)
            · rw [hC2, Finset.sum_mul]; exact Finset.sum_le_sum fun k _ => htt k
            · rw [zero_add, add_comm q k]; exact hrec k
        _ ≤ C2 * Gp + (C1 * E + 2⁻¹ * ∑ k ∈ Finset.range m, t k) := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
            gcongr
            exact (ENNReal.sum_le_tsum _).trans (hosc 0)
        _ = _ := by ring
    refine (half_absorb hS h1).trans ?_
    calc 2 * (C2 * Gp + C1 * E) ≤ 2 * ((C1 + C2) * Gp + (C1 + C2) * E) := by
          gcongr
          · exact le_add_self
          · exact le_self_add
      _ = _ := by ring

/-- The gradient vanishes a.e. on the zero set. -/
lemma vanish {p : ℝ} (hp : 1 ≤ p) {ψ : X → ℂ} {G : X → X →L[ℝ] ℂ} (hψ : Measurable ψ)
    (hG : Measurable G) (hR : Rem μ ψ G) (hGp : ∫⁻ x, ‖G x‖ₑ ^ p ∂μ ≠ ∞)
    (hN : Tendsto (modN μ p G) (𝓝 0) (𝓝 0)) : ∀ᵐ x ∂μ, ψ x = 0 → G x = 0 := by
  obtain ⟨q, C, hC, hrec⟩ := recursion_weighted (X := X) μ p 0 hp le_rfl one_pos
  have hrec := hrec ψ G hψ hG hR
  set n := Module.finrank ℝ X with hn
  set β := μ (ball (0 : X) 1) with hβ
  have hβt : β ≠ ∞ := measure_ball_lt_top.ne
  simp only [ENNReal.rpow_zero, one_pow, one_mul, add_zero, ENNReal.rpow_natCast] at hrec
  -- oscillation tends to zero
  have hosc : Tendsto (fun k : ℕ => C * (((2 : ℝ≥0∞) ^ n) ^ (k + 1) * osc μ p G (rr (k + 1))))
      atTop (𝓝 0) := by
    rw [ENNReal.tendsto_atTop_zero]
    intro ε hε
    obtain ⟨η, hη0, hη⟩ : ∃ η : ℝ≥0∞, 0 < η ∧ C * (2 * β * η) ≤ ε := by
      have hc : C * (2 * β) ≠ ∞ := ENNReal.mul_ne_top hC (ENNReal.mul_ne_top (by simp) hβt)
      refine ⟨ε / (C * (2 * β) + 1), ENNReal.div_pos hε.ne' (by simp [hc]), ?_⟩
      calc C * (2 * β * (ε / (C * (2 * β) + 1))) = (C * (2 * β)) * (ε / (C * (2 * β) + 1)) := by
            ring
        _ ≤ (C * (2 * β) + 1) * (ε / (C * (2 * β) + 1)) := by gcongr; exact le_self_add
        _ ≤ ε := ENNReal.mul_div_le
    obtain ⟨δ, hδ, hδN⟩ := Metric.eventually_nhds_iff_ball.1
      ((ENNReal.tendsto_nhds_zero.1 hN) η hη0)
    obtain ⟨k0, hk0⟩ := exists_rr_le hδ
    refine ⟨k0, fun k hk => le_trans (mul_le_mul_right ?_ _) hη⟩
    have hr : rr (k + 1) ≤ δ := (rr_anti (by omega)).trans hk0
    have h1 : ∫⁻ h in ball 0 (rr (k + 1)), modN μ p G h ∂μ ≤ η * μ (ball (0 : X) (rr (k + 1))) := by
      rw [← setLIntegral_const]
      exact setLIntegral_mono' measurableSet_ball fun h hh => hδN h (ball_subset_ball hr hh)
    have h2 : ∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ h in ball 0 (rr (k + 1)), modN μ p G (s • h) ∂μ ≤
        η * μ (ball (0 : X) (rr (k + 1))) := by
      calc _ ≤ ∫⁻ s in Icc (0 : ℝ) 1, η * μ (ball (0 : X) (rr (k + 1))) := by
            refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
            rw [← setLIntegral_const]
            refine setLIntegral_mono' measurableSet_ball fun h hh => hδN _ ?_
            rw [mem_ball_zero_iff] at hh ⊢
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
            exact ((mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_lt hh).trans_le hr
        _ = _ := by simp
    have hd : (2 : ℝ≥0∞) ^ n * 2⁻¹ ^ n = 1 := by
      rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
    calc ((2 : ℝ≥0∞) ^ n) ^ (k + 1) * osc μ p G (rr (k + 1)) ≤ ((2 : ℝ≥0∞) ^ n) ^ (k + 1) *
          (η * μ (ball (0 : X) (rr (k + 1))) + η * μ (ball (0 : X) (rr (k + 1)))) := by
          gcongr; exact add_le_add h1 h2
      _ = (2 ^ n * 2⁻¹ ^ n) ^ (k + 1) * (2 * β * η) := by rw [ball_rr]; ring
      _ = _ := by rw [hd]; simp
  set Z := ∫⁻ x, {x | ψ x = 0}.indicator (fun x => ‖G x‖ₑ ^ p) x ∂μ with hZ
  have hZm : MeasurableSet {x | ψ x = 0} := hψ (measurableSet_singleton 0)
  have hZU : ∀ k, Z ≤ massU μ p ψ G (rr k) := fun k => by
    refine lintegral_mono fun x => ?_
    refine Set.indicator_le_indicator_of_subset ?_ (fun _ => zero_le) x
    intro y hy
    simp only [Set.mem_setOf_eq] at hy ⊢
    rw [hy, norm_zero]
    exact mul_nonneg (rr_pos k).le (norm_nonneg _)
  set U : ℕ → ℝ≥0∞ := fun k => massU μ p ψ G (rr k) with hUdef
  have hUanti : Antitone U := fun i j hij => by
    refine lintegral_mono fun x => ?_
    refine Set.indicator_le_indicator_of_subset ?_ (fun _ => zero_le) x
    intro y hy
    simp only [Set.mem_setOf_eq] at hy ⊢
    exact hy.trans (mul_le_mul_of_nonneg_right (rr_anti hij) (norm_nonneg _))
  have hUt := tendsto_atTop_iInf hUanti
  set V := ⨅ k, U k with hV
  have hVt : V ≠ ∞ := ((iInf_le U 0).trans_lt
    ((massU_le μ p ψ G _).trans_lt hGp.lt_top)).ne
  have hVle : V ≤ 0 + 2⁻¹ * V := by
    refine le_of_tendsto_of_tendsto (hUt.comp (tendsto_add_atTop_nat q))
      (hosc.add (ENNReal.Tendsto.const_mul hUt (Or.inr (by simp)))) ?_
    exact Eventually.of_forall fun k => hrec k
  have hV0 : V = 0 := by simpa using half_absorb hVt hVle
  have hZ0 : Z = 0 := le_antisymm ((le_iInf hZU).trans hV0.le) zero_le
  rw [hZ, lintegral_eq_zero_iff ((by fun_prop : Measurable fun x => ‖G x‖ₑ ^ p).indicator hZm)]
    at hZ0
  filter_upwards [hZ0] with x hx hx0
  rw [Set.indicator_of_mem (by exact hx0)] at hx
  have h3 : ‖G x‖ₑ ^ p = 0 := hx
  rw [ENNReal.rpow_eq_zero_iff_of_pos (by linarith)] at h3
  rw [← ofReal_norm, ENNReal.ofReal_eq_zero] at h3
  exact norm_le_zero_iff.1 h3
