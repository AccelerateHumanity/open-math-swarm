
lemma tail_geo {D : ℝ≥0∞} (N K : ℕ) :
    ∑' j : ℕ, (if N ≤ K + j then D ^ (K + j) else 0) ≤ D ^ N * (1 - D)⁻¹ := by
  calc _ ≤ ∑' k : ℕ, (if N ≤ k then D ^ k else 0) :=
        ENNReal.tsum_comp_le_tsum_of_injective (add_right_injective K)
          (fun k : ℕ => if N ≤ k then D ^ k else 0)
    _ = ∑ k ∈ Finset.range N, (if N ≤ k then D ^ k else 0) +
        ∑' i : ℕ, (if N ≤ i + N then D ^ (i + N) else 0) :=
        (ENNReal.summable.sum_add_tsum_nat_add' (f := fun k : ℕ => if N ≤ k then D ^ k else 0)).symm
    _ = _ := by
        rw [Finset.sum_eq_zero, zero_add]
        · simp only [le_add_iff_nonneg_left, zero_le, if_true, pow_add, ENNReal.tsum_mul_right]
          rw [ENNReal.tsum_geometric, mul_comm]
        · intro k hk
          rw [if_neg (by simpa using hk)]

/-- One-dimensional summation over scales. -/
lemma scales {p a : ℝ} (hp : 1 ≤ p) (ha : a < 1) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (ρ : ℝ≥0∞) (K κ : ℕ), K ≤ κ →
      ∑' j : ℕ, ((2 : ℝ≥0∞) ^ a) ^ (κ + j) * min 1 (2⁻¹ ^ (κ + j) * ρ) ^ p ≤
        C * (∑' j : ℕ, ((2 : ℝ≥0∞) ^ a) ^ (K + j) * (if 1 ≤ 2⁻¹ ^ (K + j) * ρ then 1 else 0) +
          ((2 : ℝ≥0∞) ^ p) ^ K * ((2 : ℝ≥0∞) ^ (a - p)) ^ κ) := by
  have hp0 : 0 ≤ p := by linarith
  set A : ℝ≥0∞ := 2 ^ a with hA
  set D : ℝ≥0∞ := 2 ^ (a - p) with hD
  set Q : ℝ≥0∞ := 2 ^ p with hQ
  have hD1 : D < 1 := by
    rw [hD, show a - p = -(p - a) by ring, ENNReal.rpow_neg]
    exact ENNReal.inv_lt_one.2 (one_lt_two_rpow (by linarith))
  have hDQ : D * Q = A := by
    rw [hD, hQ, ← ENNReal.rpow_add _ _ (by norm_num) (by norm_num)]; congr 1; ring
  have hhalf : (2⁻¹ : ℝ≥0∞) ^ p * Q = 1 := by
    rw [hQ, ← ENNReal.mul_rpow_of_nonneg _ _ hp0, ENNReal.inv_mul_cancel (by simp) (by simp)]
    simp
  have hAD : A * 2⁻¹ ^ p = D := by
    rw [← hDQ, mul_assoc, mul_comm Q, hhalf, mul_one]
  have hg2 : (1 - D)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (tsub_pos_of_lt hD1).ne'
  have hpk : ∀ (x : ℝ≥0∞) (k : ℕ), (x ^ k) ^ p = (x ^ p) ^ k := fun x k => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      mul_comm]
  -- the term bound
  have hterm : ∀ (ρ : ℝ≥0∞) (k N : ℕ), ρ ≤ 2 ^ N →
      A ^ k * min 1 (2⁻¹ ^ k * ρ) ^ p ≤ Q ^ N * D ^ k := by
    intro ρ k N hρ
    calc A ^ k * min 1 (2⁻¹ ^ k * ρ) ^ p ≤ A ^ k * (2⁻¹ ^ k * 2 ^ N) ^ p := by
          gcongr; exact (min_le_right _ _).trans (by gcongr)
      _ = (A * 2⁻¹ ^ p) ^ k * Q ^ N := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0, hpk, hpk]; ring
      _ = _ := by rw [hAD, mul_comm]
  have hone : ∀ (ρ : ℝ≥0∞) (k : ℕ), 1 ≤ 2⁻¹ ^ k * ρ ↔ 2 ^ k ≤ ρ := by
    intro ρ k
    rw [← ENNReal.inv_pow, ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (by simp) (by simp),
      one_mul]
  refine ⟨1 + (1 - D)⁻¹ * A + (1 - D)⁻¹, ?_, ?_⟩
  · refine ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨by simp, ?_⟩, hg2⟩
    exact ENNReal.mul_ne_top hg2 (two_rpow_ne_top a)
  intro ρ K κ hK
  set S := ∑' j : ℕ, A ^ (K + j) * (if 1 ≤ 2⁻¹ ^ (K + j) * ρ then (1 : ℝ≥0∞) else 0) with hS
  by_cases h1 : ρ ≤ 2 ^ K
  · calc _ ≤ ∑' j : ℕ, Q ^ K * (D ^ κ * D ^ j) :=
          ENNReal.tsum_le_tsum fun j => by rw [← pow_add]; exact hterm ρ _ K h1
      _ = (1 - D)⁻¹ * (Q ^ K * D ^ κ) := by
          rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]; ring
      _ ≤ _ := by
          gcongr
          · exact le_add_self
          · exact le_add_self
  have hSS : ∑' j : ℕ, A ^ (κ + j) * min 1 (2⁻¹ ^ (κ + j) * ρ) ^ p ≤
      ∑' j : ℕ, A ^ (K + j) * min 1 (2⁻¹ ^ (K + j) * ρ) ^ p := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hK
    simp only [add_assoc]
    exact ENNReal.tsum_comp_le_tsum_of_injective (add_right_injective i)
      (fun j : ℕ => A ^ (K + j) * min 1 (2⁻¹ ^ (K + j) * ρ) ^ p)
  have hind : ∀ k : ℕ, 2 ^ k ≤ ρ → A ^ k * min 1 (2⁻¹ ^ k * ρ) ^ p ≤
      A ^ k * (if 1 ≤ 2⁻¹ ^ k * ρ then (1 : ℝ≥0∞) else 0) := by
    intro k hk
    rw [if_pos ((hone ρ k).2 hk)]
    gcongr
    exact ENNReal.rpow_le_one (min_le_left _ _) hp0
  refine hSS.trans ?_
  by_cases h2 : ∀ k, 2 ^ k ≤ ρ
  · calc _ ≤ S := ENNReal.tsum_le_tsum fun j => hind _ (h2 _)
      _ ≤ 1 * S := by rw [one_mul]
      _ ≤ _ := by
          gcongr
          · rw [add_assoc]; exact le_self_add
          · exact le_self_add
  push Not at h2
  classical
  have hm := Nat.find_spec h2
  push Not at h1
  have hmK : K < Nat.find h2 := by
    by_contra hc
    push Not at hc
    have : (2 : ℝ≥0∞) ^ Nat.find h2 ≤ 2 ^ K := pow_le_pow_right₀ (by norm_num) hc
    exact absurd (hm.trans_le this) (not_lt.2 h1.le)
  obtain ⟨m, hm1⟩ : ∃ m, Nat.find h2 = m + 1 := ⟨Nat.find h2 - 1, by omega⟩
  have hmρ : 2 ^ m ≤ ρ := by
    by_contra hc
    have := Nat.find_min' h2 (not_le.1 hc)
    omega
  rw [hm1] at hm
  have hAm : A ^ m ≤ S := by
    have h := ENNReal.le_tsum (f := fun j : ℕ =>
      A ^ (K + j) * (if 1 ≤ 2⁻¹ ^ (K + j) * ρ then (1 : ℝ≥0∞) else 0)) (m - K)
    simp only [show K + (m - K) = m by omega] at h
    rwa [if_pos ((hone ρ m).2 hmρ), mul_one] at h
  calc _ ≤ ∑' j : ℕ, (A ^ (K + j) * (if 1 ≤ 2⁻¹ ^ (K + j) * ρ then (1 : ℝ≥0∞) else 0) +
        Q ^ (m + 1) * (if m + 1 ≤ K + j then D ^ (K + j) else 0)) := by
        refine ENNReal.tsum_le_tsum fun j => ?_
        by_cases hj : m + 1 ≤ K + j
        · rw [if_pos hj]
          exact (hterm ρ _ _ hm.le).trans le_add_self
        · refine (hind _ (le_trans ?_ hmρ)).trans le_self_add
          exact pow_le_pow_right₀ (by norm_num) (by omega)
    _ ≤ S + Q ^ (m + 1) * (D ^ (m + 1) * (1 - D)⁻¹) := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_left]
        gcongr
        exact tail_geo _ _
    _ = S + (1 - D)⁻¹ * A * A ^ m := by
        rw [← mul_assoc, ← mul_pow, mul_comm Q, hDQ, pow_succ]; ring
    _ ≤ S + (1 - D)⁻¹ * A * S := by gcongr
    _ = (1 + (1 - D)⁻¹ * A) * S := by ring
    _ ≤ _ := mul_le_mul' le_self_add le_self_add

lemma unit_diff (z w : ℂ) (hw : w ≠ 0) :
    ‖(starRingEnd ℂ) z / (‖z‖ : ℂ) - (starRingEnd ℂ) w / (‖w‖ : ℂ)‖ ≤ 2 * ‖z - w‖ / ‖w‖ := by
  have hw' : 0 < ‖w‖ := norm_pos_iff.2 hw
  by_cases hz : z = 0
  · simp [hz, hw'.ne']
  have hz' : 0 < ‖z‖ := norm_pos_iff.2 hz
  have h1 : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast hz'.ne'
  have h2 : (‖w‖ : ℂ) ≠ 0 := by exact_mod_cast hw'.ne'
  have h3 : (starRingEnd ℂ) z / (‖z‖ : ℂ) - (starRingEnd ℂ) w / (‖w‖ : ℂ) =
      ((starRingEnd ℂ) z * ((‖w‖ - ‖z‖ : ℝ) : ℂ) + (‖z‖ : ℂ) * (starRingEnd ℂ) (z - w)) /
        ((‖z‖ : ℂ) * ‖w‖) := by
    rw [map_sub]; push_cast; field_simp; ring
  rw [h3, norm_div, norm_mul, Complex.norm_real, Complex.norm_real, norm_norm, norm_norm,
    div_le_div_iff₀ (by positivity) hw']
  have h4 : ‖(starRingEnd ℂ) z * ((‖w‖ - ‖z‖ : ℝ) : ℂ) + (‖z‖ : ℂ) * (starRingEnd ℂ) (z - w)‖ ≤
      ‖z‖ * ‖z - w‖ + ‖z‖ * ‖z - w‖ := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_eq_abs]
      gcongr
      rw [abs_sub_comm]; exact abs_norm_sub_norm_le z w
    · rw [norm_mul, RCLike.norm_conj, Complex.norm_real, norm_norm]
  nlinarith

lemma unit_le (z : ℂ) : ‖(starRingEnd ℂ) z / (‖z‖ : ℂ)‖ ≤ 1 := by
  rw [norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm]
  exact div_self_le_one _

/-- The phase-corrected gradient, operator valued. -/
noncomputable def PG (ψ : X → ℂ) (G : X → X →L[ℝ] ℂ) : X → X →L[ℝ] ℂ :=
  fun x => ((starRingEnd ℂ) (ψ x) / (‖ψ x‖ : ℂ)) • G x

lemma measurable_PG {ψ : X → ℂ} {G : X → X →L[ℝ] ℂ} (hψ : Measurable ψ) (hG : Measurable G) :
    Measurable (PG ψ G) := by
  unfold PG
  have : Measurable fun x => (starRingEnd ℂ) (ψ x) / (‖ψ x‖ : ℂ) := by
    refine Measurable.div ?_ ?_
    · exact Complex.continuous_conj.measurable.comp hψ
    · exact Complex.measurable_ofReal.comp hψ.norm
  exact this.smul hG

/-- Weight. -/
noncomputable def wt (ψ : X → ℂ) (G : X → X →L[ℝ] ℂ) (u : ℝ) (x : X) : ℝ≥0∞ :=
  min 1 (ENNReal.ofReal u * (‖G x‖ₑ / ‖ψ x‖ₑ))

lemma PG_diff (ψ : X → ℂ) (G : X → X →L[ℝ] ℂ) {u : ℝ} (hu : 0 < u) (x h : X) (hh : ‖h‖ < u) :
    ‖PG ψ G (x + h) - PG ψ G x‖ₑ ≤ ‖G (x + h) - G x‖ₑ +
      (ENNReal.ofReal (2 / u) * ‖ψ (x + h) - ψ x - G x h‖ₑ + 2 * (‖G x‖ₑ * wt ψ G u x)) := by
  set P : X → ℂ := fun x => (starRingEnd ℂ) (ψ x) / (‖ψ x‖ : ℂ) with hP
  have h1 : ‖PG ψ G (x + h) - PG ψ G x‖ ≤ ‖G (x + h) - G x‖ + ‖P (x + h) - P x‖ * ‖G x‖ := by
    have : PG ψ G (x + h) - PG ψ G x = P (x + h) • (G (x + h) - G x) + (P (x + h) - P x) • G x := by
      simp only [PG, hP]; module
    rw [this]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul]
    gcongr
    exact mul_le_of_le_one_left (norm_nonneg _) (unit_le _)
  have h2 : ‖P (x + h) - P x‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    linarith [unit_le (ψ (x + h)), unit_le (ψ x)]
  have e2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  -- reduce to a bound for the second term
  suffices h3 : ENNReal.ofReal (‖P (x + h) - P x‖ * ‖G x‖) ≤
      ENNReal.ofReal (2 / u) * ‖ψ (x + h) - ψ x - G x h‖ₑ + 2 * (‖G x‖ₑ * wt ψ G u x) by
    calc ‖PG ψ G (x + h) - PG ψ G x‖ₑ ≤
          ENNReal.ofReal (‖G (x + h) - G x‖ + ‖P (x + h) - P x‖ * ‖G x‖) := by
          rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal h1
      _ = ‖G (x + h) - G x‖ₑ + ENNReal.ofReal (‖P (x + h) - P x‖ * ‖G x‖) := by
          rw [ENNReal.ofReal_add (norm_nonneg _) (by positivity), ofReal_norm]
      _ ≤ _ := by gcongr
  have hbig : wt ψ G u x = 1 → ENNReal.ofReal (‖P (x + h) - P x‖ * ‖G x‖) ≤
      ENNReal.ofReal (2 / u) * ‖ψ (x + h) - ψ x - G x h‖ₑ + 2 * (‖G x‖ₑ * wt ψ G u x) := by
    intro hw
    rw [hw, mul_one]
    refine le_trans ?_ le_add_self
    rw [← ofReal_norm (G x), e2, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by gcongr)
  by_cases hG0 : ‖G x‖ = 0
  · rw [hG0]; simp
  have hGpos : 0 < ‖G x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hG0)
  have hGe : ‖G x‖ₑ ≠ 0 := by
    rw [← ofReal_norm]; exact (ENNReal.ofReal_pos.2 hGpos).ne'
  by_cases hψ0 : ψ x = 0
  · apply hbig
    have : ‖G x‖ₑ / ‖ψ x‖ₑ = ∞ := by
      rw [hψ0, enorm_zero]; exact ENNReal.div_zero hGe
    rw [wt, this, ENNReal.mul_top (by simpa using hu)]
    simp
  have hψpos : 0 < ‖ψ x‖ := norm_pos_iff.2 hψ0
  have hwe : ENNReal.ofReal u * (‖G x‖ₑ / ‖ψ x‖ₑ) = ENNReal.ofReal (u * ‖G x‖ / ‖ψ x‖) := by
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_div_of_pos hψpos,
      ← ENNReal.ofReal_mul hu.le, mul_div_assoc]
  by_cases hw : 1 ≤ u * ‖G x‖ / ‖ψ x‖
  · apply hbig
    rw [wt, hwe]
    exact min_eq_left (by rwa [ENNReal.one_le_ofReal])
  push Not at hw
  have hwt : wt ψ G u x = ENNReal.ofReal (u * ‖G x‖ / ‖ψ x‖) := by
    rw [wt, hwe]
    exact min_eq_right (by rw [ENNReal.ofReal_le_one]; exact hw.le)
  rw [hwt, ← ofReal_norm, ← ofReal_norm (G x), e2, ← ENNReal.ofReal_mul (norm_nonneg _),
    ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 / u by positivity),
    ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 2 by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  set r := ‖ψ (x + h) - ψ x - G x h‖ with hr
  have h4 : ‖ψ (x + h) - ψ x‖ ≤ r + ‖G x‖ * u := by
    calc ‖ψ (x + h) - ψ x‖ = ‖(ψ (x + h) - ψ x - G x h) + G x h‖ := by congr 1; ring
      _ ≤ r + ‖G x h‖ := norm_add_le _ _
      _ ≤ _ := by gcongr; exact ((G x).le_opNorm h).trans (by gcongr)
  have h5 : ‖P (x + h) - P x‖ ≤ 2 * (r + ‖G x‖ * u) / ‖ψ x‖ :=
    (unit_diff _ _ hψ0).trans (by gcongr)
  have h6 : ‖G x‖ / ‖ψ x‖ ≤ 1 / u := by
    rw [div_le_div_iff₀ hψpos hu]
    rw [div_lt_one hψpos] at hw
    linarith
  calc ‖P (x + h) - P x‖ * ‖G x‖ ≤ 2 * (r + ‖G x‖ * u) / ‖ψ x‖ * ‖G x‖ := by gcongr
    _ = 2 * r * (‖G x‖ / ‖ψ x‖) + 2 * (‖G x‖ * (u * ‖G x‖ / ‖ψ x‖)) := by ring
    _ ≤ 2 * r * (1 / u) + 2 * (‖G x‖ * (u * ‖G x‖ / ‖ψ x‖)) := by gcongr
    _ = _ := by ring
