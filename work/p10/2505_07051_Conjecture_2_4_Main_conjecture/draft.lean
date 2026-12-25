import Mathlib

namespace Swarm

open Filter Topology Finset MeasureTheory

/-- The real number `ζ(2) = π² / 6`, as the real part of Mathlib's Riemann zeta function at `2`. -/
noncomputable def zetaTwo : ℝ := (riemannZeta 2).re

/-- The constant `µ = γ/2 + ln(24 ζ(2))/4 - ζ(2)/2` of the conjecture, with `γ` the
Euler-Mascheroni constant. -/
noncomputable def mu : ℝ :=
  Real.eulerMascheroniConstant / 2 + Real.log (24 * zetaTwo) / 4 - zetaTwo / 2

/-- The quantity `∑_{n=1}^{M} B(2,n)/n - ζ(2) M + (1/2) ln M`, where `B(2,n) = σ₁(n)` is the sum of
the divisors of `n`. -/
noncomputable def discrepancy (M : ℕ) : ℝ :=
  ∑ n ∈ Icc 1 M, (ArithmeticFunction.sigma 1 n : ℝ) / n - zetaTwo * M + 1 / 2 * Real.log M

/-- Conjecture 2.4 (Main conjecture) of S. Starr, "Some Observations about the Generalized
Abundancy Index", arXiv:2505.07051: the averages
`(1/N) ∑_{M=1}^{N} (∑_{n=1}^{M} B(2,n)/n - ζ(2) M + (1/2) ln M)` converge to `-µ` as `N → ∞`, where
`B(2,n) = σ₁(n)` and `µ = γ/2 + ln(24 ζ(2))/4 - ζ(2)/2`. -/
def Statement : Prop :=
  Tendsto (fun N : ℕ => 1 / (N : ℝ) * ∑ M ∈ Icc 1 N, discrepancy M) atTop (𝓝 (-mu))

lemma zetaTwo_eq : zetaTwo = Real.pi ^ 2 / 6 := by
  unfold zetaTwo
  rw [riemannZeta_two]
  have : ((Real.pi : ℂ) ^ 2 / 6) = ((Real.pi ^ 2 / 6 : ℝ) : ℂ) := by push_cast; rfl
  rw [this, Complex.ofReal_re]

lemma mu_eq : mu = (Real.eulerMascheroniConstant + Real.log 2 + Real.log Real.pi - zetaTwo) / 2 := by
  have h : 24 * zetaTwo = (2 * Real.pi) ^ 2 := by rw [zetaTwo_eq]; ring
  unfold mu
  rw [h, Real.log_pow, Real.log_mul (by norm_num) Real.pi_ne_zero]
  push_cast; ring

/-! ### The exact identity -/

lemma sigma_div (n : ℕ) (hn : n ≠ 0) :
    (ArithmeticFunction.sigma 1 n : ℝ) / n = ∑ d ∈ n.divisors, 1 / (d : ℝ) := by
  rw [ArithmeticFunction.sigma_one_apply, ← Nat.sum_div_divisors, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd' := Nat.dvd_of_mem_divisors hd
  have hd0 : (d : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [Nat.cast_div hd' hd0]
  field_simp

lemma divisors_eq (K n : ℕ) (hn : n ≠ 0) (hK : n ≤ K) :
    n.divisors = (Icc 1 K).filter (fun k => k ∣ n) := by
  ext k
  simp only [Nat.mem_divisors, mem_filter, mem_Icc]
  constructor
  · rintro ⟨h, _⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos h (Nat.pos_of_ne_zero hn),
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h).trans hK⟩, h⟩
  · rintro ⟨_, h⟩
    exact ⟨h, hn⟩

lemma sum_sigma (K N : ℕ) (hN : N ≤ K) :
    ∑ n ∈ Icc 1 N, (ArithmeticFunction.sigma 1 n : ℝ) / n
      = ∑ k ∈ Icc 1 K, ((N / k : ℕ) : ℝ) / k := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih (by omega), sigma_div _ (by omega),
      divisors_eq K (N + 1) (by omega) hN, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Nat.succ_div]
    split_ifs <;> push_cast <;> ring

lemma sum_sum_sigma (K N : ℕ) (hN : N ≤ K) :
    ∑ M ∈ Icc 1 N, ∑ n ∈ Icc 1 M, (ArithmeticFunction.sigma 1 n : ℝ) / n
      = ∑ k ∈ Icc 1 K, (((N / k : ℕ) : ℝ) * (N + 1) / k
          - ((N / k : ℕ) : ℝ) * (((N / k : ℕ) : ℝ) + 1) / 2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih (by omega), sum_sigma K (N + 1) hN,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk0 : (k : ℝ) ≠ 0 := by
      have := (mem_Icc.1 hk).1
      exact_mod_cast (by omega : k ≠ 0)
    rw [Nat.succ_div]
    split_ifs with h
    · have h2 : (N : ℝ) + 1 = k * (((N / k : ℕ) : ℝ) + 1) := by
        have h3 : (N + 1) / k = N / k + 1 := by rw [Nat.succ_div, ite_eq_left h]
        have h4 := Nat.mul_div_cancel' h
        rw [h3] at h4
        exact_mod_cast h4.symm
      push_cast
      generalize ((N / k : ℕ) : ℝ) = q at *
      have : (N : ℝ) = k * (q + 1) - 1 := by linarith
      rw [this]
      field_simp
      ring
    · push_cast
      field_simp
      ring

/-- The function `t ↦ {1/t}(1 - {1/t})`. -/
noncomputable def G (t : ℝ) : ℝ := Int.fract (1 / t) * (1 - Int.fract (1 / t))

lemma fract_nat_div (N k : ℕ) : Int.fract ((N : ℝ) / k) = (N : ℝ) / k - ((N / k : ℕ) : ℝ) := by
  have : ((⌊(N : ℝ) / k⌋ : ℤ) : ℝ) = ((N / k : ℕ) : ℝ) := by
    rw [← Nat.floor_div_eq_div (K := ℝ), natCast_floor_eq_intCast_floor (by positivity)]
  rw [← this]; rfl

lemma key (N : ℕ) :
    ∑ M ∈ Icc 1 N, ∑ n ∈ Icc 1 M, (ArithmeticFunction.sigma 1 n : ℝ) / n
      = (N : ℝ) ^ 2 / 2 * ∑ k ∈ Icc 1 N, 1 / (k : ℝ) ^ 2 - (N : ℝ) / 2 * ∑ k ∈ Icc 1 N, 1 / (k : ℝ)
        + 1 / 2 * ∑ k ∈ Icc 1 N, G ((k : ℝ) / N)
        + ∑ n ∈ Icc 1 N, (ArithmeticFunction.sigma 1 n : ℝ) / n := by
  rw [sum_sum_sigma N N le_rfl, sum_sigma N N le_rfl, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk0 : (k : ℝ) ≠ 0 := by
    have := (mem_Icc.1 hk).1
    exact_mod_cast (by omega : k ≠ 0)
  unfold G
  rw [one_div_div, fract_nat_div]
  field_simp
  ring

/-! ### Elementary limits -/

lemma hasSum_two : Tendsto (fun N : ℕ => ∑ k ∈ Icc 1 N, 1 / (k : ℝ) ^ 2) atTop (𝓝 zetaTwo) := by
  have h := (hasSum_zeta_two.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  rw [zetaTwo_eq]
  refine h.congr fun N => ?_
  simp only [Function.comp]
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
  simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero,
    zero_add]
  rfl

lemma inv_nat : Tendsto (fun N : ℕ => 1 / (N : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat

lemma tail_upper (N : ℕ) (hN : 1 ≤ N) :
    zetaTwo ≤ ∑ k ∈ Icc 1 N, 1 / (k : ℝ) ^ 2 + 1 / N := by
  have hl : Tendsto (fun N : ℕ => ∑ k ∈ Icc 1 N, 1 / (k : ℝ) ^ 2 + 1 / (N : ℝ)) atTop
      (𝓝 zetaTwo) := by simpa using hasSum_two.add inv_nat
  refine le_of_tendsto hl ((eventually_ge_atTop N).mono fun m hm => ?_)
  induction m, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    refine le_trans ?_ ih
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
    have : 1 / ((m : ℝ) + 1) ^ 2 + 1 / ((m : ℝ) + 1) ≤ 1 / m := by
      rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) hm0]
      nlinarith [sq_nonneg (m : ℝ)]
    push_cast
    linarith

lemma tail_lower (N : ℕ) :
    ∑ k ∈ Icc 1 N, 1 / (k : ℝ) ^ 2 + 1 / ((N : ℝ) + 1) ≤ zetaTwo := by
  have hl : Tendsto (fun N : ℕ => ∑ k ∈ Icc 1 N, 1 / (k : ℝ) ^ 2 + 1 / ((N : ℝ) + 1)) atTop
      (𝓝 zetaTwo) := by
    simpa using hasSum_two.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine ge_of_tendsto hl ((eventually_ge_atTop N).mono fun m hm => ?_)
  induction m, hm using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih =>
    refine le_trans ih ?_
    rw [Finset.sum_Icc_succ_top (by omega)]
    have : 1 / ((m : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) ^ 2 + 1 / ((m : ℝ) + 1 + 1) := by
      rw [div_add_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    push_cast
    linarith

lemma tail_lim : Tendsto (fun N : ℕ => (N : ℝ) * (∑ k ∈ Icc 1 N, 1 / (k : ℝ) ^ 2 - zetaTwo)) atTop
    (𝓝 (-1)) := by
  have h1 : Tendsto (fun N : ℕ => -((N : ℝ) / ((N : ℝ) + 1))) atTop (𝓝 (-1)) :=
    (tendsto_natCast_div_add_atTop (1 : ℝ)).neg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1 ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have h := tail_upper N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    have h2 : (N : ℝ) * (1 / N) = 1 := by field_simp
    nlinarith
  · filter_upwards with N
    have h := tail_lower N
    have h2 : (N : ℝ) / ((N : ℝ) + 1) = N * (1 / ((N : ℝ) + 1)) := by ring
    rw [h2]
    nlinarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)]

lemma harm_lim : Tendsto (fun N : ℕ => ∑ k ∈ Icc 1 N, 1 / (k : ℝ) - Real.log N) atTop
    (𝓝 Real.eulerMascheroniConstant) := by
  refine Real.tendsto_harmonic_sub_log.congr fun N => ?_
  rw [harmonic_eq_sum_Icc]
  push_cast
  simp [one_div]

lemma log_div_lim : Tendsto (fun N : ℕ => Real.log N / N) atTop (𝓝 0) := by
  have h := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  exact h.comp tendsto_natCast_atTop_atTop

lemma mean_lim : Tendsto (fun N : ℕ =>
    (∑ n ∈ Icc 1 N, (ArithmeticFunction.sigma 1 n : ℝ) / n) / N) atTop (𝓝 zetaTwo) := by
  have hH : Tendsto (fun N : ℕ => (∑ k ∈ Icc 1 N, 1 / (k : ℝ)) / N) atTop (𝓝 0) := by
    have h := (harm_lim.mul inv_nat).add log_div_lim
    rw [mul_zero, add_zero] at h
    refine h.congr fun N => ?_
    ring
  have hlow : Tendsto (fun N : ℕ => ∑ k ∈ Icc 1 N, 1 / (k : ℝ) ^ 2
      - (∑ k ∈ Icc 1 N, 1 / (k : ℝ)) / N) atTop (𝓝 zetaTwo) := by
    simpa using hasSum_two.sub hH
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hasSum_two ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    rw [sum_sigma N N le_rfl, Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (mem_Icc.1 hk).1
    have h1 := (Int.fract_lt_one ((N : ℝ) / k)).le
    rw [fract_nat_div] at h1
    have h2 : (N : ℝ) / k - 1 ≤ ((N / k : ℕ) : ℝ) := by linarith
    calc 1 / (k : ℝ) ^ 2 - 1 / (k : ℝ) / N = ((N : ℝ) / k - 1) / k / N := by field_simp
      _ ≤ _ := by gcongr
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
    rw [sum_sigma N N le_rfl, Finset.sum_div]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (mem_Icc.1 hk).1
    calc ((N / k : ℕ) : ℝ) / k / N ≤ ((N : ℝ) / k) / k / N := by
          gcongr
          exact Nat.cast_div_le
      _ = 1 / (k : ℝ) ^ 2 := by field_simp

/-! ### Stirling -/

lemma stir_lim : Tendsto (fun n : ℕ => Real.log (Stirling.stirlingSeq n)) atTop
    (𝓝 (Real.log Real.pi / 2)) := by
  have h := (Real.continuousAt_log (Real.sqrt_pos.2 Real.pi_pos).ne').tendsto.comp
    Stirling.tendsto_stirlingSeq_sqrt_pi
  rwa [Real.log_sqrt Real.pi_pos.le] at h

lemma log_fact (n : ℕ) (hn : 1 ≤ n) : Real.log (n.factorial : ℝ) =
    Real.log (Stirling.stirlingSeq n) + 1 / 2 * Real.log 2 + 1 / 2 * Real.log n
      + n * Real.log n - n := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [Stirling.log_stirlingSeq_formula, Real.log_mul (by norm_num) hn0,
    Real.log_div hn0 (Real.exp_pos 1).ne', Real.log_exp]
  ring

lemma sum_log (N : ℕ) : ∑ M ∈ Icc 1 N, Real.log (M : ℝ) = Real.log (N.factorial : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (by positivity) (by positivity)]
    ring

lemma fact_lim : Tendsto (fun N : ℕ => Real.log (N.factorial : ℝ) / N - Real.log N) atTop
    (𝓝 (-1)) := by
  have h := (((stir_lim.add_const (1 / 2 * Real.log 2)).mul inv_nat).add
    (log_div_lim.const_mul (1 / 2))).sub_const 1
  simp only [mul_zero, zero_sub, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  rw [log_fact N hN]
  field_simp
  ring

/-! ### The Riemann sum -/

lemma G_nonneg (t : ℝ) : 0 ≤ G t :=
  mul_nonneg (Int.fract_nonneg _) (by linarith [Int.fract_lt_one (1 / t)])

lemma G_le (t : ℝ) : G t ≤ 1 := by
  unfold G
  nlinarith [Int.fract_nonneg (1 / t), Int.fract_lt_one (1 / t)]

lemma G_norm (t : ℝ) : ‖G t‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (G_nonneg t)]; exact G_le t

lemma G_meas : Measurable G := by
  unfold G
  have : Measurable (fun t : ℝ => Int.fract (1 / t)) := measurable_fract.comp (by fun_prop)
  exact this.mul (measurable_const.sub this)

lemma G_int (a b : ℝ) : IntervalIntegrable G volume a b :=
  (intervalIntegrable_const (c := (1 : ℝ))).mono_fun G_meas.aestronglyMeasurable
    (Eventually.of_forall fun t => by simpa using G_norm t)

lemma G_cont (t : ℝ) (ht : t ≠ 0) : ContinuousAt G t := by
  have h : Continuous ((fun x : ℝ => x * (1 - x)) ∘ Int.fract) :=
    ContinuousOn.comp_fract'' (by fun_prop) (by norm_num)
  have h2 : ContinuousAt (fun t : ℝ => 1 / t) t := by fun_prop (disch := assumption)
  exact ContinuousAt.comp (f := fun t : ℝ => 1 / t) h.continuousAt h2

lemma piece (m : ℕ) (hm : 1 ≤ m) :
    ∫ t in (1 / ((m : ℝ) + 1))..(1 / (m : ℝ)), G t
      = -2 + (2 * m + 1) * (Real.log (m + 1) - Real.log m) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hle : 1 / ((m : ℝ) + 1) ≤ 1 / (m : ℝ) := by gcongr; linarith
  have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
  have hc : ∫ t in (1 / ((m : ℝ) + 1))..(1 / (m : ℝ)), G t
      = ∫ t in (1 / ((m : ℝ) + 1))..(1 / (m : ℝ)),
        (-(t ^ 2)⁻¹ + (2 * m + 1) * t⁻¹ - m * (m + 1)) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
    rw [Set.uIoc_of_le hle] at ht
    have ht0 : 0 < t := hpos.trans ht.1
    have h1 : (m : ℝ) ≤ 1 / t := by
      rw [le_div_iff₀ ht0]; have := (le_div_iff₀ hm0).1 ht.2; linarith
    have h2 : 1 / t < m + 1 := by
      rw [div_lt_iff₀ ht0]; have := (div_lt_iff₀ (by positivity)).1 ht.1; linarith
    have hf : Int.fract (1 / t) = 1 / t - m := by
      have : ⌊1 / t⌋ = (m : ℤ) := Int.floor_eq_iff.2 ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
      rw [Int.fract, this]; norm_cast
    unfold G
    rw [hf]
    field_simp
    ring
  rw [hc, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => t⁻¹ + (2 * m + 1) * Real.log t - m * (m + 1) * t)]
  · rw [Real.log_div one_ne_zero hm0.ne', Real.log_div one_ne_zero (by positivity), Real.log_one]
    field_simp
    ring
  · intro t ht
    rw [Set.uIcc_of_le hle] at ht
    have ht0 : t ≠ 0 := (hpos.trans_le ht.1).ne'
    have := ((hasDerivAt_inv ht0).add ((Real.hasDerivAt_log ht0).const_mul (2 * (m : ℝ) + 1))).sub
      ((hasDerivAt_id t).const_mul ((m : ℝ) * (m + 1)))
    rw [mul_one] at this
    exact this
  · apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [Set.uIcc_of_le hle] at ht
    have ht0 : t ≠ 0 := (hpos.trans_le ht.1).ne'
    apply ContinuousAt.continuousWithinAt
    have : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0
    fun_prop (disch := assumption)

lemma partial_int (K : ℕ) :
    ∫ t in (1 / ((K : ℝ) + 1))..1, G t
      = -2 * K + (2 * K + 1) * Real.log (K + 1) - 2 * Real.log (K.factorial : ℝ) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have h := piece (K + 1) (by omega)
    push_cast at h ⊢
    rw [← intervalIntegral.integral_add_adjacent_intervals (G_int _ (1 / ((K : ℝ) + 1))) (G_int _ _),
      ih, h, Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    push_cast
    ring

lemma int_G : ∫ t in (0 : ℝ)..1, G t = 2 - Real.log 2 - Real.log Real.pi := by
  have h1 : Tendsto (fun K : ℕ => ∫ t in (1 / ((K : ℝ) + 1))..1, G t) atTop
      (𝓝 (2 - Real.log 2 - Real.log Real.pi)) := by
    have h := ((stir_lim.comp (tendsto_add_atTop_nat 1)).const_mul 2).const_sub (2 - Real.log 2)
    have e : 2 - Real.log 2 - 2 * (Real.log Real.pi / 2) = 2 - Real.log 2 - Real.log Real.pi := by
      ring
    rw [e] at h
    refine h.congr fun K => ?_
    have h2 := log_fact (K + 1) (by omega)
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)] at h2
    push_cast at h2
    rw [partial_int]
    simp only [Function.comp]
    linear_combination 2 * h2
  have h2 : Tendsto (fun K : ℕ => ∫ t in (1 / ((K : ℝ) + 1))..1, G t) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, G t)) := by
    have h0 : Tendsto (fun K : ℕ => ∫ t in (0 : ℝ)..(1 / ((K : ℝ) + 1)), G t) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun K => ?_) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0)
        (b := 1 / ((K : ℝ) + 1)) (f := G) (C := 1) fun t _ => G_norm t
      rwa [sub_zero, one_mul, abs_of_pos (by positivity)] at this
    have h := h0.const_sub (∫ t in (0 : ℝ)..1, G t)
    rw [sub_zero] at h
    refine h.congr fun K => ?_
    rw [← intervalIntegral.integral_add_adjacent_intervals (G_int 0 (1 / ((K : ℝ) + 1)))
      (G_int _ 1)]
    ring
  exact tendsto_nhds_unique h2 h1

lemma riemann_eq (N : ℕ) (hN : 1 ≤ N) :
    ∫ t in (0 : ℝ)..1, G ((⌈t * (N : ℝ)⌉₊ : ℝ) / N) = (∑ k ∈ Icc 1 N, G ((k : ℝ) / N)) / N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hc : ∀ i : ℕ, Set.EqOn (fun _ : ℝ => G (((i + 1 : ℕ) : ℝ) / N))
      (fun t : ℝ => G ((⌈t * (N : ℝ)⌉₊ : ℝ) / N))
      (Set.uIoc ((i : ℝ) / N) (((i + 1 : ℕ) : ℝ) / N)) := by
    intro i t ht
    rw [Set.uIoc_of_le (by gcongr; omega)] at ht
    have h1 := (div_lt_iff₀ hN0).1 ht.1
    have h2 := (le_div_iff₀ hN0).1 ht.2
    have : ⌈t * (N : ℝ)⌉₊ = i + 1 := by
      rw [Nat.ceil_eq_iff (by omega)]
      exact ⟨by simpa using h1, h2⟩
    simp only [this]
  have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
    (f := fun t : ℝ => G ((⌈t * (N : ℝ)⌉₊ : ℝ) / N)) (a := fun i : ℕ => (i : ℝ) / N) (n := N)
    (fun i _ => (intervalIntegrable_const (c := G (((i + 1 : ℕ) : ℝ) / N))).congr (hc i))
  simp only [Nat.cast_zero, zero_div, div_self hN0.ne'] at h
  have hr : ∑ k ∈ Icc 1 N, G ((k : ℝ) / N) = ∑ i ∈ range N, G (((i + 1 : ℕ) : ℝ) / N) := by
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun k : ℕ => G ((k : ℝ) / N)) 0 N 1]
    rfl
  rw [← h, hr, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => hc i ht),
    intervalIntegral.integral_const, smul_eq_mul]
  push_cast
  field_simp
  ring

lemma riemann_lim : Tendsto (fun N : ℕ => (∑ k ∈ Icc 1 N, G ((k : ℝ) / N)) / N) atTop
    (𝓝 (2 - Real.log 2 - Real.log Real.pi)) := by
  rw [← int_G]
  have h : Tendsto (fun N : ℕ => ∫ t in (0 : ℝ)..1, G ((⌈t * (N : ℝ)⌉₊ : ℝ) / N)) atTop
      (𝓝 (∫ t in (0 : ℝ)..1, G t)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
      (Eventually.of_forall fun N => ?_)
      (Eventually.of_forall fun N => Eventually.of_forall fun t _ => G_norm _)
      intervalIntegrable_const (Eventually.of_forall fun t ht => ?_)
    · have : Measurable (fun t : ℝ => (⌈t * (N : ℝ)⌉₊ : ℝ) / N) :=
        (measurable_from_nat.comp (Nat.measurable_ceil.comp (measurable_id.mul_const _))).div_const _
      exact (G_meas.comp this).aestronglyMeasurable
    · rw [Set.uIoc_of_le zero_le_one] at ht
      have h1 : Tendsto (fun N : ℕ => (⌈t * (N : ℝ)⌉₊ : ℝ) / N) atTop (𝓝 t) :=
        (tendsto_nat_ceil_mul_div_atTop ht.1.le).comp tendsto_natCast_atTop_atTop
      exact (G_cont t ht.1.ne').tendsto.comp h1
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  exact riemann_eq N hN

/-! ### Assembly -/

lemma sum_id (N : ℕ) : ∑ M ∈ Icc 1 N, (M : ℝ) = N * (N + 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; push_cast; ring

theorem solution : Statement := by
  unfold Statement
  have h := (((((tail_lim.const_mul (1 / 2)).sub_const (zetaTwo / 2)).sub
    (harm_lim.const_mul (1 / 2))).add (riemann_lim.const_mul (1 / 2))).add mean_lim).add
    (fact_lim.const_mul (1 / 2))
  have e : 1 / 2 * -1 - zetaTwo / 2 - 1 / 2 * Real.eulerMascheroniConstant
      + 1 / 2 * (2 - Real.log 2 - Real.log Real.pi) + zetaTwo + 1 / 2 * -1 = -mu := by
    rw [mu_eq]; ring
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  unfold discrepancy
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_id, sum_log, key]
  field_simp
  ring

end Swarm
