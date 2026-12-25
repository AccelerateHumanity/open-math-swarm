
/-- `2 ^ (-k)`. -/
noncomputable def rr (k : ℕ) : ℝ := (1 / 2) ^ k

lemma rr_pos (k : ℕ) : 0 < rr k := by unfold rr; positivity

lemma ofReal_rr (k : ℕ) : ENNReal.ofReal (rr k) = (2⁻¹ : ℝ≥0∞) ^ k := by
  rw [rr, ENNReal.ofReal_pow (by norm_num)]
  congr 1
  rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
  simp

lemma ofReal_rr_rpow (b : ℝ) (k : ℕ) :
    ENNReal.ofReal (rr k) ^ (-b) = ((2 : ℝ≥0∞) ^ b) ^ k := by
  rw [ofReal_rr, ENNReal.rpow_neg, ← ENNReal.inv_rpow, ← ENNReal.inv_pow, inv_inv,
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    mul_comm]

lemma two_rpow_ne_top (b : ℝ) : (2 : ℝ≥0∞) ^ b ≠ ∞ :=
  ENNReal.rpow_ne_top_of_ne_zero (by norm_num) (by norm_num)

lemma two_rpow_ne_zero (b : ℝ) : (2 : ℝ≥0∞) ^ b ≠ 0 := by
  exact (ENNReal.rpow_pos (by norm_num) (by norm_num)).ne'

lemma ball_rr (k : ℕ) :
    μ (ball (0 : X) (rr k)) = (2⁻¹ ^ Module.finrank ℝ X) ^ k * μ (ball 0 1) := by
  rw [Measure.addHaar_ball_of_pos μ _ (rr_pos k), ENNReal.ofReal_pow (rr_pos k).le, ofReal_rr]
  congr 1
  rw [← pow_mul, ← pow_mul, mul_comm]

/-- Existence of the number of scales to jump. -/
lemma exists_scale (C a : ℝ) (hC : 0 < C) (ha : a < 1) :
    ∃ q M : ℕ, 3 ≤ q ∧ M ≠ 0 ∧ (15 * M : ℝ) ≤ 2 ^ (q - 1) ∧ C * (2 ^ a) ^ q ≤ M := by
  have h1 : Tendsto (fun q : ℕ => ((2 : ℝ) ^ (a - 1)) ^ q) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have h2 : Tendsto (fun q : ℕ => ((1 : ℝ) / 2) ^ q) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h3 : Tendsto (fun q : ℕ => 15 * (C * ((2 : ℝ) ^ (a - 1)) ^ q + 2 * (1 / 2) ^ q)) atTop
      (𝓝 0) := by
    simpa using ((h1.const_mul C).add (h2.const_mul 2)).const_mul 15
  obtain ⟨q, hq, hq3⟩ := ((h3.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))).and
    (eventually_ge_atTop 3)).exists
  refine ⟨q, ⌈C * (2 ^ a) ^ q⌉₊ + 1, hq3, by omega, ?_, ?_⟩
  · have h4 : (⌈C * (2 ^ a) ^ q⌉₊ : ℝ) < C * (2 ^ a) ^ q + 1 := Nat.ceil_lt_add_one (by positivity)
    have h5 : ((2 : ℝ) ^ (a - 1)) ^ q * 2 ^ q = (2 ^ a) ^ q := by
      rw [← mul_pow, Real.rpow_sub_one (by norm_num)]
      congr 1; field_simp
    have h6 : ((1 : ℝ) / 2) ^ q * 2 ^ q = 1 := by rw [← mul_pow]; norm_num
    have h7 : (2 : ℝ) ^ (q - 1) = 1 / 2 * 2 ^ q := by
      obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
      simp only [Nat.add_sub_cancel, pow_succ]; ring
    have h8 : (0 : ℝ) < 2 ^ q := by positivity
    push_cast
    rw [h7]
    calc 15 * ((⌈C * (2 ^ a) ^ q⌉₊ : ℝ) + 1) ≤ 15 * (C * (2 ^ a) ^ q + 2) := by linarith
      _ = 15 * (C * ((2 : ℝ) ^ (a - 1)) ^ q + 2 * (1 / 2) ^ q) * 2 ^ q := by
        rw [← h5]; linear_combination (-30 : ℝ) * h6
      _ ≤ _ := by gcongr
  · push_cast
    linarith [Nat.le_ceil (C * ((2 : ℝ) ^ a) ^ q)]

/-- The recursion, weighted form. -/
lemma recursion_weighted (p a : ℝ) (hp : 1 ≤ p) (ha0 : 0 ≤ a) (ha : a < 1) :
    ∃ q : ℕ, ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (ψ : X → ℂ) (G : X → X →L[ℝ] ℂ), Measurable ψ →
      Measurable G → Rem μ ψ G → ∀ k : ℕ,
      ((2 : ℝ≥0∞) ^ a) ^ (k + q) * massU μ p ψ G (rr (k + q)) ≤
        C * (((2 : ℝ≥0∞) ^ (Module.finrank ℝ X + a)) ^ (k + 1) * osc μ p G (rr (k + 1))) +
        2⁻¹ * (((2 : ℝ≥0∞) ^ a) ^ k * massU μ p ψ G (rr k)) := by
  set n := Module.finrank ℝ X with hn
  obtain ⟨q, M, hq, hM0, hM1, hM2⟩ := exists_scale (2 * (2 ^ p * 2 ^ n)) a (by positivity) ha
  set A : ℝ≥0∞ := 2 ^ a with hA
  set β := μ (ball (0 : X) 1) with hβ
  have hβ0 : β ≠ 0 := (measure_ball_pos μ _ one_pos).ne'
  have hβt : β ≠ ∞ := measure_ball_lt_top.ne
  have hAt : A ≠ ∞ := two_rpow_ne_top a
  have hA0 : A ≠ 0 := two_rpow_ne_zero a
  set Λ : ℝ := 2 ^ (q - 1) with hΛ
  set C0 : ℝ≥0∞ := 2 ^ p + (2 * ENNReal.ofReal Λ) ^ p with hC0
  have hC0t : C0 ≠ ∞ := by
    refine ENNReal.add_ne_top.2 ⟨two_rpow_ne_top p, ENNReal.rpow_ne_top_of_nonneg (by linarith) ?_⟩
    exact ENNReal.mul_ne_top (by norm_num) ENNReal.ofReal_ne_top
  refine ⟨q, β⁻¹ * A ^ (q - 1) * C0, ?_, ?_⟩
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hβ0)
      (ENNReal.pow_ne_top hAt)) hC0t
  intro ψ G hψ hG hR k
  have hΛ3 : (3 : ℝ) ≤ Λ := by
    have : (2 : ℝ) ^ 2 ≤ Λ := pow_le_pow_right₀ (by norm_num) (by omega)
    linarith
  have h := recursion μ hp hψ hG hR (rr (k + q)) Λ (rr_pos _) hΛ3 M hM0 hM1
  have e1 : Λ * rr (k + q) = rr (k + 1) := by
    obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    simp only [hΛ, rr, Nat.add_sub_cancel]
    rw [show k + (r + 1) = r + (k + 1) by ring, pow_add _ r, ← mul_assoc, ← mul_pow]
    norm_num
  have e2 : 2 * (Λ * rr (k + q)) = rr k := by
    rw [e1]; simp only [rr, pow_succ]; ring
  rw [e2, mul_assoc 2 Λ, e2, e1, ball_rr, ball_rr, ← hβ, ← hn] at h
  set d2 : ℝ≥0∞ := 2⁻¹ ^ n with hd2
  have hd : (2 : ℝ≥0∞) ^ n * d2 = 1 := by
    rw [hd2, ← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
  have hB : (2 : ℝ≥0∞) ^ ((n : ℝ) + a) = 2 ^ n * A := by
    rw [ENNReal.rpow_add _ _ (by norm_num) (by norm_num), ENNReal.rpow_natCast]
  set U1 := massU μ p ψ G (rr (k + q))
  set U0 := massU μ p ψ G (rr k)
  set o := osc μ p G (rr (k + 1))
  have hq1 : k + q = (k + 1) + (q - 1) := by omega
  -- multiply
  have h2 : (β⁻¹ * A ^ (q - 1) * (2 ^ n * A) ^ (k + 1)) * (d2 ^ (k + 1) * β * U1) =
      A ^ (k + q) * U1 := by
    calc _ = (β⁻¹ * β) * (A ^ (q - 1) * A ^ (k + 1)) * (2 ^ n * d2) ^ (k + 1) * U1 := by ring
      _ = _ := by
        rw [hd, ENNReal.inv_mul_cancel hβ0 hβt, ← pow_add, hq1, add_comm (q - 1)]; simp
  have h3 : (β⁻¹ * A ^ (q - 1) * (2 ^ n * A) ^ (k + 1)) * (2 ^ p * (d2 ^ k * β / M) * U0) =
      (2 ^ p * 2 ^ n * A ^ q / M) * (A ^ k * U0) := by
    have : A ^ q = A ^ (q - 1) * A := by rw [← pow_succ]; congr 1; omega
    rw [this]
    simp only [div_eq_mul_inv]
    calc _ = (β⁻¹ * β) * (2 ^ n * d2) ^ k *
          ((2 ^ p * 2 ^ n * (A ^ (q - 1) * A) * (M : ℝ≥0∞)⁻¹) * (A ^ k * U0)) := by ring
      _ = _ := by rw [hd, ENNReal.inv_mul_cancel hβ0 hβt]; simp
  have h4 : 2 ^ p * 2 ^ n * A ^ q / M ≤ 2⁻¹ := by
    have h5 : ENNReal.ofReal (2 * (2 ^ p * 2 ^ n) * (2 ^ a) ^ q) ≤ M := by
      rw [← ENNReal.ofReal_natCast]; exact ENNReal.ofReal_le_ofReal hM2
    have h6 : ENNReal.ofReal (2 * (2 ^ p * 2 ^ n) * (2 ^ a) ^ q) =
        2 * (2 ^ p * 2 ^ n * A ^ q) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_rpow_of_pos (by norm_num),
        ← ENNReal.ofReal_rpow_of_pos (by norm_num)]
      simp [hA, mul_assoc]
    rw [h6] at h5
    refine ENNReal.div_le_of_le_mul ?_
    rw [← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_comm]
    exact h5
  calc A ^ (k + q) * U1 = _ := h2.symm
    _ ≤ (β⁻¹ * A ^ (q - 1) * (2 ^ n * A) ^ (k + 1)) *
        (C0 * o + 2 ^ p * (d2 ^ k * β / M) * U0) := by gcongr
    _ = β⁻¹ * A ^ (q - 1) * C0 * ((2 ^ n * A) ^ (k + 1) * o) +
        (2 ^ p * 2 ^ n * A ^ q / M) * (A ^ k * U0) := by rw [mul_add, h3]; ring
    _ ≤ _ := by rw [hB]; gcongr
