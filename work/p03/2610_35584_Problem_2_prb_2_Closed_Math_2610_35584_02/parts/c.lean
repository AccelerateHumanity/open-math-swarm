
lemma rr_anti {i j : ℕ} (h : i ≤ j) : rr j ≤ rr i :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

/-- The geometric constant. -/
noncomputable def geo (B : ℝ≥0∞) : ℝ≥0∞ := (1 - B⁻¹)⁻¹

lemma geo_ne_top {B : ℝ≥0∞} (hB : 1 < B) : geo B ≠ ∞ := by
  refine ENNReal.inv_ne_top.2 (tsub_pos_of_lt ?_).ne'
  exact ENNReal.inv_lt_one.2 hB

lemma geo_eq {B : ℝ≥0∞} (hB : 1 < B) (hBt : B ≠ ∞) : geo B * B⁻¹ + 1 = geo B := by
  have h0 : B⁻¹ < 1 := ENNReal.inv_lt_one.2 hB
  have h := ENNReal.tsum_geometric B⁻¹
  have h2 := tsum_eq_zero_add' (f := fun n : ℕ => B⁻¹ ^ n) ENNReal.summable
  simp only [pow_succ, ENNReal.tsum_mul_right, pow_zero] at h2
  rw [geo, ← h, add_comm]
  exact h2.symm

lemma one_lt_two_rpow {b : ℝ} (hb : 0 < b) : (1 : ℝ≥0∞) < 2 ^ b :=
  ENNReal.one_lt_rpow (by norm_num) hb

lemma rpow_neg_anti {b : ℝ} (hb : 0 ≤ b) {x y : ℝ≥0∞} (h : x ≤ y) : y ^ (-b) ≤ x ^ (-b) := by
  rw [ENNReal.rpow_neg, ENNReal.rpow_neg, ENNReal.inv_le_inv]
  exact ENNReal.rpow_le_rpow h hb

lemma pow_le_of_mem_ball {b : ℝ} (hb : 0 < b) {k : ℕ} {h : X} (hh : h ∈ ball (0 : X) (rr k)) :
    ((2 : ℝ≥0∞) ^ b) ^ k ≤ ‖h‖ₑ ^ (-b) := by
  rw [← ofReal_rr_rpow]
  refine rpow_neg_anti hb.le ?_
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (mem_ball_zero_iff.1 hh).le

lemma pw_sum {b : ℝ} (hb : 0 < b) (K : ℕ) (h : X) :
    ∑' j : ℕ, (ball (0 : X) (rr (K + j))).indicator (fun _ => ((2 : ℝ≥0∞) ^ b) ^ (K + j)) h ≤
      geo (2 ^ b) * (ball (0 : X) (rr K)).indicator (fun h => ‖h‖ₑ ^ (-b)) h := by
  set B : ℝ≥0∞ := 2 ^ b with hB
  have hB1 : 1 < B := one_lt_two_rpow hb
  have hBt : B ≠ ∞ := two_rpow_ne_top b
  have hB0 : B ≠ 0 := two_rpow_ne_zero b
  have hg := geo_eq hB1 hBt
  set t : ℕ → ℝ≥0∞ := fun j =>
    (ball (0 : X) (rr (K + j))).indicator (fun _ => B ^ (K + j)) h with ht
  have h1 : ∀ N, h ∈ ball (0 : X) (rr (K + N)) →
      ∑ j ∈ Finset.range (N + 1), t j ≤ geo B * B ^ (K + N) := by
    intro N
    induction N with
    | zero =>
      intro hh
      simp only [zero_add, Finset.sum_range_one, ht, Set.indicator_of_mem hh]
      refine le_mul_of_one_le_left zero_le ?_
      rw [← hg]; exact le_add_self
    | succ N ih =>
      intro hh
      rw [Finset.sum_range_succ]
      have h2 : t (N + 1) = B ^ (K + (N + 1)) := Set.indicator_of_mem hh _
      have h3 := ih (ball_subset_ball (rr_anti (by omega)) hh)
      rw [h2]
      calc _ ≤ geo B * B ^ (K + N) + B ^ (K + (N + 1)) := by gcongr
        _ = (geo B * B⁻¹ + 1) * B ^ (K + (N + 1)) := by
          have : B⁻¹ * B ^ (K + (N + 1)) = B ^ (K + N) := by
            rw [← add_assoc, pow_succ', ← mul_assoc, ENNReal.inv_mul_cancel hB0 hBt, one_mul]
          rw [add_mul, mul_assoc, this, one_mul]
        _ = _ := by rw [hg]
  refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
  induction N with
  | zero => simp
  | succ N ih =>
    by_cases hh : h ∈ ball (0 : X) (rr (K + N))
    · refine (h1 N hh).trans ?_
      rw [Set.indicator_of_mem (ball_subset_ball (rr_anti (by omega)) hh)]
      gcongr
      exact pow_le_of_mem_ball hb hh
    · rw [Finset.sum_range_succ]
      have : t N = 0 := Set.indicator_of_notMem hh _
      change _ + t N ≤ _
      rw [this, add_zero]; exact ih

lemma exists_rr_le {x : ℝ} (hx : 0 < x) : ∃ k, rr k ≤ x := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hx (show (1 / 2 : ℝ) < 1 by norm_num)
  exact ⟨k, hk.le⟩

lemma pw_le {b : ℝ} (hb : 0 < b) (K : ℕ) (h : X) (hh0 : h ≠ 0) :
    (ball (0 : X) (rr K)).indicator (fun h => ‖h‖ₑ ^ (-b)) h ≤
    2 ^ b * ∑' j : ℕ, (ball (0 : X) (rr (K + j))).indicator
      (fun _ => ((2 : ℝ≥0∞) ^ b) ^ (K + j)) h := by
  classical
  by_cases hh : h ∈ ball (0 : X) (rr K)
  swap
  · rw [Set.indicator_of_notMem hh]; exact zero_le
  rw [Set.indicator_of_mem hh]
  have hex : ∃ j, h ∉ ball (0 : X) (rr (K + j)) := by
    obtain ⟨k, hk⟩ := exists_rr_le (norm_pos_iff.2 hh0)
    refine ⟨k, fun hc => ?_⟩
    have := mem_ball_zero_iff.1 hc
    linarith [rr_anti (show k ≤ K + k by omega)]
  have hm := Nat.find_spec hex
  have hm0 : Nat.find hex ≠ 0 := fun h0 => by rw [h0] at hm; exact hm hh
  obtain ⟨m, hm1⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have hm2 : h ∈ ball (0 : X) (rr (K + m)) := by
    by_contra hc
    have := Nat.find_min' hex hc
    omega
  rw [hm1, mem_ball_zero_iff, not_lt] at hm
  calc ‖h‖ₑ ^ (-b) ≤ ((2 : ℝ≥0∞) ^ b) ^ (K + (m + 1)) := by
        rw [← ofReal_rr_rpow]
        refine rpow_neg_anti hb.le ?_
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal hm
    _ = 2 ^ b * (ball (0 : X) (rr (K + m))).indicator
      (fun _ => ((2 : ℝ≥0∞) ^ b) ^ (K + m)) h := by
        rw [Set.indicator_of_mem hm2, ← add_assoc, pow_succ']
    _ ≤ _ := by
        gcongr
        exact ENNReal.le_tsum (f := fun j => (ball (0 : X) (rr (K + j))).indicator
          (fun _ => ((2 : ℝ≥0∞) ^ b) ^ (K + j)) h) m

lemma sum_ball {b : ℝ} (hb : 0 < b) (K : ℕ) {Φ : X → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∑' j : ℕ, ((2 : ℝ≥0∞) ^ b) ^ (K + j) * ∫⁻ h in ball 0 (rr (K + j)), Φ h ∂μ ≤
      geo (2 ^ b) * ∫⁻ h in ball 0 (rr K), ‖h‖ₑ ^ (-b) * Φ h ∂μ := by
  calc _ = ∫⁻ h, (∑' j : ℕ, (ball (0 : X) (rr (K + j))).indicator
        (fun _ => ((2 : ℝ≥0∞) ^ b) ^ (K + j)) h) * Φ h ∂μ := by
        simp_rw [← ENNReal.tsum_mul_right]
        rw [lintegral_tsum]
        · congr 1; ext j
          rw [← lintegral_const_mul _ hΦ, ← lintegral_indicator measurableSet_ball]
          congr 1; ext h
          by_cases hh : h ∈ ball (0 : X) (rr (K + j)) <;> simp [hh]
        · intro j
          exact ((measurable_const.indicator measurableSet_ball).mul hΦ).aemeasurable
    _ ≤ ∫⁻ h, (geo (2 ^ b) * (ball (0 : X) (rr K)).indicator (fun h => ‖h‖ₑ ^ (-b)) h) * Φ h ∂μ :=
        lintegral_mono fun h => mul_le_mul_left (pw_sum hb K h) _
    _ = _ := by
        rw [← lintegral_indicator measurableSet_ball, ← lintegral_const_mul]
        · congr 1; ext h
          by_cases hh : h ∈ ball (0 : X) (rr K) <;> simp [hh, mul_assoc]
        · exact Measurable.indicator (by fun_prop) measurableSet_ball

lemma ball_le_sum [Nontrivial X] {b : ℝ} (hb : 0 < b) (K : ℕ) {Φ : X → ℝ≥0∞}
    (hΦ : Measurable Φ) :
    ∫⁻ h in ball 0 (rr K), ‖h‖ₑ ^ (-b) * Φ h ∂μ ≤
    2 ^ b * ∑' j : ℕ, ((2 : ℝ≥0∞) ^ b) ^ (K + j) * ∫⁻ h in ball 0 (rr (K + j)), Φ h ∂μ := by
  calc _ = ∫⁻ h, (ball (0 : X) (rr K)).indicator (fun h => ‖h‖ₑ ^ (-b)) h * Φ h ∂μ := by
        rw [← lintegral_indicator measurableSet_ball]
        congr 1; ext h
        by_cases hh : h ∈ ball (0 : X) (rr K) <;> simp [hh]
    _ ≤ ∫⁻ h, 2 ^ b * ((∑' j : ℕ, (ball (0 : X) (rr (K + j))).indicator
        (fun _ => ((2 : ℝ≥0∞) ^ b) ^ (K + j)) h) * Φ h) ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [Measure.ae_ne μ (0 : X)] with h hh
        rw [← mul_assoc]
        exact mul_le_mul_left (pw_le hb K h hh) _
    _ = _ := by
        rw [lintegral_const_mul]
        swap
        · refine Measurable.mul ?_ hΦ
          exact Measurable.tsum fun j => measurable_const.indicator measurableSet_ball
        congr 1
        simp_rw [← ENNReal.tsum_mul_right]
        rw [lintegral_tsum]
        · congr 1; ext j
          rw [← lintegral_const_mul _ hΦ, ← lintegral_indicator measurableSet_ball]
          congr 1; ext h
          by_cases hh : h ∈ ball (0 : X) (rr (K + j)) <;> simp [hh]
        · intro j
          exact ((measurable_const.indicator measurableSet_ball).mul hΦ).aemeasurable

/-- Weighted energy on small increments. -/
noncomputable def energy {V : Type*} [NormedAddCommGroup V] (p b r : ℝ) (f : X → V) : ℝ≥0∞ :=
  ∫⁻ h in ball 0 r, ‖h‖ₑ ^ (-b) * modN μ p f h ∂μ

lemma scaled_le {b r s : ℝ} (hb : (Module.finrank ℝ X : ℝ) ≤ b) (hs : 0 < s) (hs1 : s ≤ 1)
    {Φ : X → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ h in ball 0 r, ‖h‖ₑ ^ (-b) * Φ (s • h) ∂μ ≤ ∫⁻ h in ball 0 r, ‖h‖ₑ ^ (-b) * Φ h ∂μ := by
  have hb0 : 0 ≤ b := le_trans (by positivity) hb
  set Ψ : X → ℝ≥0∞ := (ball (0 : X) r).indicator fun h => ‖h‖ₑ ^ (-b) * Φ h with hΨ
  have hΨm : Measurable Ψ := Measurable.indicator (by fun_prop) measurableSet_ball
  have hs0 : ENNReal.ofReal s ≠ 0 := by simpa using hs
  have h1 : ∫⁻ h, Ψ (s • h) ∂μ =
      ENNReal.ofReal |(s ^ Module.finrank ℝ X)⁻¹| * ∫⁻ h, Ψ h ∂μ := by
    rw [← lintegral_map hΨm (measurable_const_smul s), Measure.map_addHaar_smul μ hs.ne',
      lintegral_smul_measure]
    rfl
  calc _ = ∫⁻ h, (ball (0 : X) r).indicator (fun h => ‖h‖ₑ ^ (-b) * Φ (s • h)) h ∂μ :=
        (lintegral_indicator measurableSet_ball _).symm
    _ ≤ ∫⁻ h, ENNReal.ofReal s ^ b * Ψ (s • h) ∂μ := by
        refine lintegral_mono fun h => ?_
        by_cases hh : h ∈ ball (0 : X) r
        · have hsh : s • h ∈ ball (0 : X) r := by
            rw [mem_ball_zero_iff] at hh ⊢
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs]
            exact (mul_le_of_le_one_left (norm_nonneg _) hs1).trans_lt hh
          rw [Set.indicator_of_mem hh, hΨ, Set.indicator_of_mem hsh, ← mul_assoc]
          refine le_of_eq ?_
          congr 1
          rw [enorm_smul, Real.enorm_eq_ofReal hs.le,
            ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top enorm_ne_top, ← mul_assoc,
            ← ENNReal.rpow_add _ _ hs0 ENNReal.ofReal_ne_top]
          simp
        · rw [Set.indicator_of_notMem hh]; exact zero_le
    _ = (ENNReal.ofReal s ^ b * ENNReal.ofReal |(s ^ Module.finrank ℝ X)⁻¹|) * ∫⁻ h, Ψ h ∂μ := by
        rw [lintegral_const_mul _ (by fun_prop), h1, mul_assoc]
    _ ≤ 1 * ∫⁻ h, Ψ h ∂μ := by
        gcongr
        rw [abs_of_pos (by positivity), ENNReal.ofReal_rpow_of_pos hs,
          ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_one]
        rw [← div_eq_mul_inv, div_le_one (by positivity), ← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge hs hs1 hb
    _ = _ := by rw [one_mul, hΨ, lintegral_indicator measurableSet_ball]

lemma modN_zero {V : Type*} [NormedAddCommGroup V] {p : ℝ} (hp : 1 ≤ p) (f : X → V) :
    modN μ p f 0 = 0 := by
  simp [modN, show 0 < p by linarith]

lemma osc_sum {p b : ℝ} (hp : 1 ≤ p) (hb0 : 0 < b) (hb : (Module.finrank ℝ X : ℝ) ≤ b)
    {G : X → X →L[ℝ] ℂ} (hG : Measurable G) (K : ℕ) :
    ∑' j : ℕ, ((2 : ℝ≥0∞) ^ b) ^ (K + j) * osc μ p G (rr (K + j)) ≤
      2 * geo (2 ^ b) * energy μ p b (rr K) G := by
  have hN := measurable_modN (p := p) μ hG
  have h2 : Measurable fun z : X × ℝ => modN μ p G (z.2 • z.1) := hN.comp (by fun_prop)
  simp_rw [osc, mul_add]
  rw [ENNReal.tsum_add]
  have h1 := sum_ball μ hb0 K hN
  have hm : ∀ r, Measurable fun s : ℝ => ∫⁻ h in ball 0 r, modN μ p G (s • h) ∂μ := fun r =>
    Measurable.lintegral_prod_right' (f := fun z : ℝ × X => modN μ p G (z.1 • z.2))
      (hN.comp (by fun_prop))
  have h3 : ∑' j : ℕ, ((2 : ℝ≥0∞) ^ b) ^ (K + j) *
      ∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ h in ball 0 (rr (K + j)), modN μ p G (s • h) ∂μ ≤
      geo (2 ^ b) * energy μ p b (rr K) G := by
    calc _ = ∫⁻ s in Icc (0 : ℝ) 1, ∑' j : ℕ, ((2 : ℝ≥0∞) ^ b) ^ (K + j) *
          ∫⁻ h in ball 0 (rr (K + j)), modN μ p G (s • h) ∂μ := by
          rw [lintegral_tsum fun j => ((hm _).const_mul _).aemeasurable]
          congr 1; ext j
          rw [lintegral_const_mul _ (hm _)]
      _ ≤ ∫⁻ s in Icc (0 : ℝ) 1, geo (2 ^ b) * energy μ p b (rr K) G := by
          refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
          refine (sum_ball μ hb0 K (Φ := fun h => modN μ p G (s • h))
            (hN.comp (by fun_prop))).trans ?_
          gcongr
          rcases hs.1.eq_or_lt with h0 | h0
          · simp [← h0, modN_zero μ hp]
          · exact scaled_le μ hb h0 hs.2 hN
      _ = _ := by simp
  calc _ ≤ geo (2 ^ b) * energy μ p b (rr K) G + geo (2 ^ b) * energy μ p b (rr K) G :=
        add_le_add h1 h3
    _ = _ := by ring
