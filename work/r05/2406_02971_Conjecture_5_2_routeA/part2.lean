
/-! ### The binomial weights -/

lemma β_nonneg (x i : ℕ) : 0 ≤ β x i := by
  induction x generalizing i with
  | zero => cases i <;> simp [β]
  | succ x ih =>
    cases i with
    | zero => simp only [β]; linarith [ih 0]
    | succ i => simp only [β]; linarith [ih i, ih (i + 1)]

lemma β_big {x i : ℕ} (h : x < i) : β x i = 0 := by
  induction x generalizing i with
  | zero => obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩; simp [β]
  | succ x ih =>
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    simp only [β]; rw [ih (by omega), ih (by omega)]; ring

lemma β_step (x m : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range (m + 1), β (x + 1) i * f i
      = 2 / 3 * ∑ i ∈ range (m + 1), β x i * f i + 1 / 3 * ∑ i ∈ range m, β x i * f (i + 1) := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ' (fun i => β x i * f i)]
  simp only [β, mul_add, Finset.mul_sum, add_mul, Finset.sum_add_distrib]
  have h1 : ∀ i, 2 / 3 * β x (i + 1) * f (i + 1) = 2 / 3 * (β x (i + 1) * f (i + 1)) :=
    fun i => by ring
  have h2 : ∀ i, 1 / 3 * β x i * f (i + 1) = 1 / 3 * (β x i * f (i + 1)) := fun i => by ring
  simp only [h1, h2]; ring

lemma β_gen (x m : ℕ) (hm : x < m) (z : ℝ) :
    ∑ i ∈ range m, β x i * z ^ i = ((2 + z) / 3) ^ x := by
  induction x generalizing m with
  | zero =>
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Finset.sum_range_succ']; simp [β]
  | succ x ih =>
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [β_step, ih _ (by omega)]
    have : ∀ i, β x i * z ^ (i + 1) = z * (β x i * z ^ i) := fun i => by ring
    simp only [this]
    rw [← Finset.mul_sum, ih _ (by omega), pow_succ]; ring

lemma β_sum (x m : ℕ) (hm : x < m) : ∑ i ∈ range m, β x i = 1 := by
  have := β_gen x m hm 1
  simp only [one_pow, mul_one] at this
  rw [this]; norm_num

lemma β_le_one (x i : ℕ) : β x i ≤ 1 := by
  rw [← β_sum x (x + i + 1) (by omega)]
  exact Finset.single_le_sum (f := fun i => β x i) (fun j _ => β_nonneg x j)
    (Finset.mem_range.mpr (by omega))

lemma β_mean (x m : ℕ) (hm : x < m) : ∑ i ∈ range m, β x i * (i : ℝ) = x / 3 := by
  induction x generalizing m with
  | zero =>
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Finset.sum_range_succ']; simp [β]
  | succ x ih =>
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [β_step x k (fun i => (i : ℝ)), ih _ (by omega)]
    push_cast
    simp only [mul_add, mul_one, Finset.sum_add_distrib]
    rw [ih _ (by omega), β_sum _ _ (by omega)]; ring

lemma β_second (x m : ℕ) (hm : x < m) :
    ∑ i ∈ range m, β x i * (i : ℝ) ^ 2 = x ^ 2 / 9 + 2 * x / 9 := by
  induction x generalizing m with
  | zero =>
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [Finset.sum_range_succ']; simp [β]
  | succ x ih =>
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [β_step x k (fun i => (i : ℝ) ^ 2), ih _ (by omega)]
    have : ∀ i : ℕ, β x i * ((i + 1 : ℕ) : ℝ) ^ 2
        = β x i * (i : ℝ) ^ 2 + 2 * (β x i * (i : ℝ)) + β x i := fun i => by push_cast; ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [ih _ (by omega), β_sum _ _ (by omega), β_mean _ _ (by omega)]; push_cast; ring

lemma β_var (x m : ℕ) (hm : x < m) :
    ∑ i ∈ range m, (β x i * ((i : ℝ) - (x : ℝ) / 3) ^ 2 : ℝ) = 2 * (x : ℝ) / 9 := by
  have h : ∀ i : ℕ, (β x i * ((i : ℝ) - (x : ℝ) / 3) ^ 2 : ℝ)
      = β x i * (i : ℝ) ^ 2 + (-(2 * (x : ℝ) / 3)) * (β x i * (i : ℝ))
        + ((x : ℝ) ^ 2 / 9) * β x i := by
    intro i; ring
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, β_second _ _ hm, β_mean _ _ hm, β_sum _ _ hm]
  ring

lemma collision (x m M : ℕ) (hm : x < m) (hM : 0 < M) (hx : x ≤ M ^ 2) :
    1 / (4 * ((M : ℝ) + 1)) ≤ ∑ i ∈ range m, β x i ^ 2 := by
  classical
  set I := (range m).filter (fun i : ℕ => |(i : ℝ) - x / 3| ≤ M) with hI
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hdiv1 : ((x / 3 : ℕ) : ℝ) ≤ x / 3 := by
    have : 3 * (x / 3) ≤ x := by omega
    have : (3 : ℝ) * ((x / 3 : ℕ) : ℝ) ≤ x := by exact_mod_cast this
    linarith
  have hdiv2 : (x : ℝ) / 3 < ((x / 3 : ℕ) : ℝ) + 1 := by
    have : x < 3 * (x / 3) + 3 := by omega
    have : (x : ℝ) < 3 * ((x / 3 : ℕ) : ℝ) + 3 := by exact_mod_cast this
    linarith
  have hcard : (I.card : ℝ) ≤ 2 * M + 2 := by
    have h1 : I ⊆ Finset.Icc (x / 3 - M) (x / 3 + M + 1) := by
      intro i hi
      have hi := (Finset.mem_filter.mp hi).2
      rw [abs_le] at hi
      rw [Finset.mem_Icc]
      constructor
      · have : ((x / 3 : ℕ) : ℝ) ≤ i + M := by linarith
        have : x / 3 ≤ i + M := by exact_mod_cast this
        omega
      · have : (i : ℝ) < ((x / 3 : ℕ) : ℝ) + 1 + M := by linarith
        have : i < x / 3 + 1 + M := by exact_mod_cast this
        omega
    have h2 := Finset.card_le_card h1
    rw [Nat.card_Icc] at h2
    have : I.card ≤ 2 * M + 2 := by omega
    exact_mod_cast this
  have hmass : (7 / 9 : ℝ) ≤ ∑ i ∈ I, β x i := by
    have h1 := β_sum x m hm
    rw [← Finset.sum_filter_add_sum_filter_not (range m) (fun i : ℕ => |(i : ℝ) - x / 3| ≤ M)] at h1
    have h2 : (M : ℝ) ^ 2 * ∑ i ∈ (range m).filter (fun i : ℕ => ¬ |(i : ℝ) - x / 3| ≤ M), β x i
        ≤ 2 * x / 9 := by
      rw [← β_var x m hm, Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum (g := fun i : ℕ => β x i * ((i : ℝ) - x / 3) ^ 2)
        fun i hi => ?_) (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun i _ _ => mul_nonneg (β_nonneg _ _) (sq_nonneg _))
      have hi := not_le.mp (Finset.mem_filter.mp hi).2
      have : (M : ℝ) ^ 2 ≤ ((i : ℝ) - x / 3) ^ 2 := by
        rw [← sq_abs ((i : ℝ) - x / 3)]; gcongr
      nlinarith [β_nonneg x i]
    have h3 : (x : ℝ) ≤ M ^ 2 := by exact_mod_cast hx
    have h4 : ∑ i ∈ (range m).filter (fun i : ℕ => ¬ |(i : ℝ) - x / 3| ≤ M), β x i ≤ 2 / 9 := by
      refine le_of_mul_le_mul_left (h2.trans ?_) (pow_pos hMr 2)
      linarith
    linarith
  have hcs := sq_sum_le_card_mul_sum_sq (s := I) (f := fun i => β x i)
  have hsub : ∑ i ∈ I, β x i ^ 2 ≤ ∑ i ∈ range m, β x i ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => sq_nonneg _
  have hnn : 0 ≤ ∑ i ∈ I, β x i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  have h5 : (49 / 81 : ℝ) ≤ (2 * M + 2) * ∑ i ∈ I, β x i ^ 2 := by
    calc (49 / 81 : ℝ) ≤ (∑ i ∈ I, β x i) ^ 2 := by nlinarith
      _ ≤ _ := hcs
      _ ≤ _ := mul_le_mul_of_nonneg_right hcard hnn
  rw [div_le_iff₀ (by positivity)]
  nlinarith

lemma growth : ∃ K : ℕ, 0 < K ∧
    18 * (Real.log (K + 1) + 1) ≤ ∑ x ∈ range K, ∑ i ∈ range K, β x i ^ 2 := by
  refine ⟨4096 ^ 2, by norm_num, ?_⟩
  have h1 : ∀ x ∈ range (4096 ^ 2), 1 / (4 * (((4096 : ℕ) : ℝ) + 1))
      ≤ ∑ i ∈ range (4096 ^ 2), β x i ^ 2 := fun x hx =>
    collision x _ 4096 (Finset.mem_range.mp hx) (by norm_num) (Finset.mem_range.mp hx).le
  refine le_trans ?_ (Finset.sum_le_sum h1)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h2 : Real.log (((4096 ^ 2 : ℕ) : ℝ) + 1) ≤ 25 := by
    calc _ ≤ Real.log (2 ^ 25) := Real.log_le_log (by positivity) (by norm_num)
      _ = 25 * Real.log 2 := by rw [Real.log_pow]; norm_num
      _ ≤ 25 := by linarith [Real.log_two_lt_d9]
  refine le_trans (by linarith : _ ≤ (18 * (25 + 1) : ℝ)) ?_
  norm_num

/-! ### Injectivity of binomial thinning, and compactness -/

lemma β_tsum (x : ℕ) (z : ℝ) : HasSum (fun r => β x r * z ^ r) (((2 + z) / 3) ^ x) := by
  rw [← β_gen x (x + 1) (Nat.lt_succ_self x) z]
  refine hasSum_sum_of_ne_finset_zero fun r hr => ?_
  rw [β_big (by simpa using hr), zero_mul]

lemma β_summable (r : ℕ) : Summable (fun x => β x r) := by
  have h : Summable (fun x : ℕ => (2 : ℝ) ^ r * (5 / 6 : ℝ) ^ x) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  refine Summable.of_nonneg_of_le (fun x => β_nonneg x r) (fun x => ?_) h
  have h1 := (β_tsum x (1 / 2)).summable.le_tsum r
    (fun j _ => mul_nonneg (β_nonneg x j) (by positivity))
  rw [(β_tsum x (1 / 2)).tsum_eq] at h1
  have h2 : (2 : ℝ) ^ r * (1 / 2) ^ r = 1 := by rw [← mul_pow]; norm_num
  calc β x r = 2 ^ r * (β x r * (1 / 2) ^ r) := by rw [mul_left_comm, h2, mul_one]
    _ ≤ 2 ^ r * ((2 + 1 / 2) / 3) ^ x := mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by norm_num

lemma thin_inj (C : ℕ → ℝ) (hC : ∀ x, |C x| ≤ 1) (h0 : ∀ r, ∑' x, β x r * C x = 0) :
    ∀ x, C x = 0 := by
  set p : FormalMultilinearSeries ℝ ℝ ℝ := FormalMultilinearSeries.ofScalars ℝ C with hp
  have hterm : ∀ (n : ℕ) (t : ℝ), p n (fun _ => t) = C n * t ^ n := by
    intro n t
    rw [hp, FormalMultilinearSeries.ofScalars_apply_eq]; simp
  have hrad : (1 : ENNReal) ≤ p.radius := by
    have := p.le_radius_of_bound (r := 1) 1 (fun n => by
      rw [NNReal.coe_one, one_pow, mul_one, hp]
      rw [FormalMultilinearSeries.ofScalars_norm]
      exact hC n)
    simpa using this
  have hball : HasFPowerSeriesOnBall p.sum p 0 1 :=
    (p.hasFPowerSeriesOnBall (lt_of_lt_of_le one_pos hrad)).mono one_pos hrad
  have hsum : ∀ t : ℝ, p.sum t = ∑' n, C n * t ^ n := by
    intro t; unfold FormalMultilinearSeries.sum
    exact tsum_congr fun n => hterm n t
  have hzero : ∀ z : ℝ, 0 < z → z < 1 → p.sum ((2 + z) / 3) = 0 := by
    intro z hz0 hz1
    rw [hsum]
    have hg : Summable (fun q : ℕ × ℕ => β q.1 q.2 * z ^ q.2) := by
      rw [summable_prod_of_nonneg (fun q => mul_nonneg (β_nonneg _ _) (by positivity))]
      refine ⟨fun x => (β_tsum x z).summable, ?_⟩
      simp only [(β_tsum _ z).tsum_eq]
      exact summable_geometric_of_lt_one (by positivity) (by linarith)
    have hf : Summable (Function.uncurry (fun x r : ℕ => C x * (β x r * z ^ r))) := by
      refine Summable.of_norm_bounded hg fun q => ?_
      simp only [Function.uncurry]
      have : 0 ≤ β q.1 q.2 * z ^ q.2 := mul_nonneg (β_nonneg _ _) (by positivity)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg this]
      nlinarith [hC q.1]
    calc ∑' x, C x * ((2 + z) / 3) ^ x = ∑' x, ∑' r, C x * (β x r * z ^ r) :=
          tsum_congr fun x => by rw [tsum_mul_left, (β_tsum x z).tsum_eq]
      _ = ∑' r, ∑' x, C x * (β x r * z ^ r) := hf.tsum_comm.symm
      _ = ∑' r : ℕ, (0 : ℝ) := tsum_congr fun r => by
          have : ∀ x, C x * (β x r * z ^ r) = (β x r * C x) * z ^ r := fun x => by ring
          simp only [this]; rw [tsum_mul_right, h0, zero_mul]
      _ = 0 := tsum_zero
  have han : AnalyticOnNhd ℝ p.sum (Metric.eball 0 1) := hball.analyticOnNhd
  have hb : Metric.eball (0 : ℝ) 1 = Metric.ball 0 1 := by
    rw [← ENNReal.ofReal_one, Metric.eball_ofReal]
  rw [hb] at han
  have hev : p.sum =ᶠ[𝓝 (3 / 4 : ℝ)] 0 := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (2 / 3 : ℝ) < 3 / 4)
      (by norm_num : (3 / 4 : ℝ) < 1)] with t ht
    have := hzero (3 * t - 2) (by linarith [ht.1]) (by linarith [ht.2])
    rw [show (2 + (3 * t - 2)) / 3 = t by ring] at this
    exact this
  have hall := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_ball (0 : ℝ) 1).isPreconnected
    (by rw [Metric.mem_ball, Real.dist_eq]; norm_num [abs_of_pos]) hev
  have hev0 : p.sum =ᶠ[𝓝 (0 : ℝ)] 0 := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht using hall ht
  have hp0 : p = 0 := hball.hasFPowerSeriesAt.eq_zero_of_eventually hev0
  intro x
  have := hterm x 1
  rw [hp0] at this
  simpa using this.symm

lemma compact_inv (K : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ δ > 0, ∀ C : ℕ → ℝ, (∀ x, |C x| ≤ 1) → (∃ x < K, η ≤ |C x|) →
      ∃ r, δ ≤ |∑' x, β x r * C x| := by
  set cl : ℝ → ℝ := fun t => max (-1) (min t 1) with hcl
  have hcl1 : ∀ t, |cl t| ≤ 1 := by
    intro t; rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  have hcl2 : ∀ t, |t| ≤ 1 → cl t = t := by
    intro t ht; rw [abs_le] at ht
    simp only [hcl]; rw [min_eq_left ht.2, max_eq_right ht.1]
  have hclc : Continuous cl := by fun_prop
  set g : ℕ → (ℕ → ℝ) → ℝ := fun r C => ∑' x, β x r * cl (C x) with hg
  have hgc : ∀ r, Continuous (g r) := by
    intro r
    refine continuous_tsum (u := fun x => β x r) (fun x => ?_) (β_summable r) (fun x C => ?_)
    · exact continuous_const.mul (hclc.comp (continuous_apply x))
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (β_nonneg x r)]
      nlinarith [hcl1 (C x), β_nonneg x r]
  set X : Set (ℕ → ℝ) := Set.univ.pi (fun _ => Set.Icc (-1 : ℝ) 1) with hX
  have hXc : IsCompact X := isCompact_univ_pi fun _ => isCompact_Icc
  set Y : Set (ℕ → ℝ) := ⋃ x ∈ Set.Iio K, {C | η ≤ |C x|} with hY
  have hYc : IsClosed Y := by
    refine (Set.finite_Iio K).isClosed_biUnion fun x _ => ?_
    exact isClosed_le continuous_const (continuous_apply x).abs
  set U : ℕ → Set (ℕ → ℝ) := fun m => ⋃ r, {C | 1 / ((m : ℝ) + 1) < |g r C|} with hU
  have hmem : ∀ C ∈ X, ∀ x, |C x| ≤ 1 := by
    intro C hC x
    have := hC x (Set.mem_univ x)
    exact abs_le.mpr this
  obtain ⟨m, hm⟩ := (hXc.inter_right hYc).elim_directed_cover U
    (fun m => isOpen_iUnion fun r => isOpen_lt continuous_const (hgc r).abs)
    (by
      rintro C ⟨hCX, hCY⟩
      simp only [hY, Set.mem_iUnion, Set.mem_Iio, Set.mem_ofPred_eq] at hCY
      obtain ⟨x, _, hx⟩ := hCY
      have hC1 := hmem C hCX
      by_contra hcon
      simp only [hU, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists, not_lt] at hcon
      have h0 : ∀ r, ∑' x, β x r * C x = 0 := by
        intro r
        have h1 : g r C = 0 := by
          by_contra hne
          obtain ⟨m, hm⟩ := exists_nat_one_div_lt (abs_pos.mpr hne)
          exact absurd (hcon m r) (not_le.mpr hm)
        rw [← h1]
        exact tsum_congr fun x => by rw [hcl2 _ (hC1 x)]
      have := thin_inj C hC1 h0 x
      rw [this, abs_zero] at hx
      linarith)
    (by
      refine directed_of_isDirected_le ?_
      intro a b hab
      refine Set.iUnion_mono fun r C hC => ?_
      simp only [Set.mem_ofPred_eq] at hC ⊢
      refine lt_of_le_of_lt ?_ hC
      have : (a : ℝ) ≤ b := by exact_mod_cast hab
      gcongr)
  refine ⟨1 / ((m : ℝ) + 1), by positivity, fun C hC ⟨x, hxK, hx⟩ => ?_⟩
  have : C ∈ X ∩ Y := by
    refine ⟨fun x _ => abs_le.mp (hC x), ?_⟩
    simp only [hY, Set.mem_iUnion, Set.mem_Iio, Set.mem_ofPred_eq]
    exact ⟨x, hxK, hx⟩
  have := hm this
  simp only [hU, Set.mem_iUnion, Set.mem_ofPred_eq] at this
  obtain ⟨r, hr⟩ := this
  refine ⟨r, hr.le.trans (le_of_eq ?_)⟩
  congr 1
  exact tsum_congr fun x => by rw [hcl2 _ (hC x)]
