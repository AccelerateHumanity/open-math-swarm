
/-! ### Fibres and densities of the push-forward -/

/-- grid cell of side `1/(n+1)` containing `x` -/
noncomputable def cell (n : ℕ) (x : E3) : Fin 3 → ℤ := fun j => ⌊((n : ℝ) + 1) * x j⌋

lemma cell_meas (n : ℕ) : Measurable (cell n) := by
  refine Measurable.of_eval fun j => ?_
  refine Int.measurable_floor.comp ?_
  have : Continuous fun x : E3 => ((n : ℝ) + 1) * x j := by fun_prop
  exact this.measurable

lemma cell_sep (x y : E3) (h : x ≠ y) : ∀ᶠ n in atTop, cell n x ≠ cell n y := by
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ y j := by
    by_contra hc
    push Not at hc
    exact h (PiLp.ext hc)
  have hp : 0 < |x j - y j| := abs_pos.2 (sub_ne_zero.2 hj)
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (1 / |x j - y j|)
  filter_upwards [eventually_ge_atTop n₀] with n hn heq
  have h1 := Int.abs_sub_lt_one_of_floor_eq_floor (congrFun heq j)
  rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0:ℝ) < n + 1)] at h1
  rw [div_lt_iff₀ hp] at hn₀
  have : (n₀ : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

lemma fibre_null (E : Set E3) (hEfin : μH[1] E < ∞) (f : E3 → ℝ) (C : ℝ≥0)
    (hf : LipschitzWith C f) :
    volume {t : ℝ | {x ∈ E | f x = t}.Infinite} = 0 := by
  let G : ℕ → (Fin 3 → ℤ) → Set ℝ := fun n i => toMeasurable volume (f '' (cell n ⁻¹' {i} ∩ E))
  let F : ℕ → ℝ → ℝ≥0∞ := fun n t => ∑' i, (G n i).indicator 1 t
  have hGm : ∀ n i, MeasurableSet (G n i) := fun n i => measurableSet_toMeasurable _ _
  have hFm : ∀ n, Measurable (F n) := fun n =>
    Measurable.tsum fun i => measurable_one.indicator (hGm n i)
  have hFi : ∀ n, ∫⁻ t, F n t ≤ C * μH[1] E := by
    intro n
    rw [lintegral_tsum fun i => (measurable_one.indicator (hGm n i)).aemeasurable]
    calc ∑' i, ∫⁻ t, (G n i).indicator 1 t
        ≤ ∑' i, (C : ℝ≥0∞) * (μH[1] : Measure E3).restrict E (cell n ⁻¹' {i}) := by
          refine tsum_le_tsum (fun i => ?_)
          rw [lintegral_indicator_one (hGm n i), measure_toMeasurable,
            Measure.restrict_apply (cell_meas n (measurableSet_singleton i)),
            ← hausdorffMeasure_real]
          simpa using hf.hausdorffMeasure_image_le (d := 1) zero_le_one (cell n ⁻¹' {i} ∩ E)
      _ = C * ∑' i, (μH[1] : Measure E3).restrict E (cell n ⁻¹' {i}) := ENNReal.tsum_mul_left
      _ = C * (μH[1] : Measure E3).restrict E (⋃ i, cell n ⁻¹' {i}) := by
          rw [measure_iUnion (pairwise_disjoint_fiber (cell n))
            fun i => cell_meas n (measurableSet_singleton i)]
      _ ≤ C * (μH[1] : Measure E3).restrict E univ := by
          gcongr
          exact subset_univ _
      _ = C * μH[1] E := by rw [Measure.restrict_apply_univ]
  have hlim : ∫⁻ t, liminf (fun n => F n t) atTop ≤ C * μH[1] E := by
    refine (lintegral_liminf_le hFm).trans ?_
    refine (liminf_le_liminf (Eventually.of_forall hFi)).trans ?_
    simp
  have hae : ∀ᵐ t : ℝ, liminf (fun n => F n t) atTop < ∞ :=
    ae_lt_top (Measurable.liminf hFm)
      (hlim.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hEfin)).ne
  refine measure_mono_null ?_ (ae_iff.1 hae)
  intro t ht
  simp only [mem_ofPred_eq, not_lt, top_le_iff]
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  obtain ⟨m, hm⟩ := exists_nat_ge r
  refine le_trans (by exact_mod_cast hm : (r : ℝ≥0∞) ≤ (m : ℝ≥0∞)) ?_
  obtain ⟨S, hS, hcard⟩ := Set.Infinite.exists_subset_card_eq ht m
  have hinj : ∀ᶠ n in atTop, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → cell n x ≠ cell n y := by
    rw [Filter.eventually_all_finset]
    intro x _
    rw [Filter.eventually_all_finset]
    intro y _
    by_cases hxy : x = y
    · exact Eventually.of_forall fun n h => absurd hxy h
    · exact (cell_sep x y hxy).mono fun n hn _ => hn
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [hinj] with n hn
  classical
  have hinj' : Set.InjOn (cell n) S := by
    intro x hx y hy hxy
    by_contra hne
    exact hn x hx y hy hne hxy
  calc (m : ℝ≥0∞) = ∑ i ∈ S.image (cell n), (1 : ℝ≥0∞) := by
        rw [Finset.sum_const, Finset.card_image_of_injOn hinj', hcard]; simp
    _ = ∑ i ∈ S.image (cell n), (G n i).indicator 1 t := by
        refine Finset.sum_congr rfl fun i hi => ?_
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hi
        have hx' := hS hx
        have : t ∈ G n (cell n x) :=
          subset_toMeasurable _ _ ⟨x, ⟨rfl, hx'.1⟩, hx'.2⟩
        rw [indicator_of_mem this]; rfl
    _ ≤ F n t := sum_le_tsum _

lemma density_bound (ν : Measure ℝ) [IsFiniteMeasure ν] :
    ∀ᵐ t : ℝ, ∃ M : ℕ, ∀ q : ℝ, 0 < q → ν (closedBall t q) ≤ ENNReal.ofReal (M * q) := by
  filter_upwards [Besicovitch.ae_tendsto_rnDeriv ν volume, Measure.rnDeriv_lt_top ν volume]
    with t ht hfin
  set c := (ν.rnDeriv volume t).toReal + 1 with hc
  have hc0 : 0 < c := by positivity
  have hlt : ν.rnDeriv volume t < ENNReal.ofReal c := by
    rw [hc]
    nth_rewrite 1 [← ENNReal.ofReal_toReal hfin.ne]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (by linarith)
  have hev := ht.eventually (gt_mem_nhds hlt)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hev⟩ := hev
  set m := (ν univ).toReal
  have hm : ν univ = ENNReal.ofReal m := (ENNReal.ofReal_toReal (measure_ne_top ν _)).symm
  have hm0 : 0 ≤ m := ENNReal.toReal_nonneg
  obtain ⟨M, hM⟩ := exists_nat_ge (max (2 * c) (m / δ))
  refine ⟨M, fun q hq => ?_⟩
  by_cases hqδ : q < δ
  · have h1 := hev (y := q) (by rw [Real.dist_eq, sub_zero, abs_of_pos hq]; exact hqδ) hq
    rw [Real.volume_closedBall] at h1
    have h2 := (ENNReal.div_le_iff (by simpa using hq) ENNReal.ofReal_ne_top).1 h1.le
    refine h2.trans ?_
    rw [← ENNReal.ofReal_mul hc0.le]
    apply ENNReal.ofReal_le_ofReal
    have := (le_max_left _ _).trans hM
    nlinarith
  · push Not at hqδ
    refine (measure_mono (subset_univ _)).trans ?_
    rw [hm]
    apply ENNReal.ofReal_le_ofReal
    have := (le_max_right _ _).trans hM
    rw [div_le_iff₀ hδ] at this
    have hM0 : (0:ℝ) ≤ M := by positivity
    nlinarith

/-! ### The good set and Fubini -/

lemma R_sub (θ : ℝ) (v w : E3) : R θ (v - w) = R θ v - R θ w := by
  unfold R; simp; ring

lemma R_cont : Continuous fun p : ℝ × E3 => R p.1 p.2 := by
  unfold R; fun_prop

lemma R_lipschitz (θ : ℝ) : LipschitzWith 2 (R θ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, ← R_sub, dist_eq_norm]
  have h := N_le_norm θ 1 one_pos le_rfl (x - y)
  have h1 : |Fa θ 1 (x - y)| ≤ N θ 1 (x - y) := le_max_left _ _
  have h2 : Fa θ 1 (x - y) = R θ (x - y) := by unfold Fa; simp
  rw [h2] at h1
  simpa using h1.trans h

/-- good pairs (point, parameter) -/
def Z (E : Set E3) (M : ℕ) : Set (E3 × ℝ) :=
  {p | p.1 ∈ E ∧ (∀ q : ℚ, 0 < q →
      (μH[1] : Measure E3).restrict E {y | |R p.2 (y - p.1)| < q} ≤ ENNReal.ofReal (M * q)) ∧
    ∀ k : ℕ, ¬ ∃ y ∈ E, 1 / ((k : ℝ) + 1) ≤ dist y p.1 ∧ dist y p.1 ≤ 1 / ((M : ℝ) + 1) ∧
      R p.2 (y - p.1) = 0}

lemma closedC (E : Set E3) (a b : ℝ) :
    IsClosed {z : E × (E3 × ℝ) | a ≤ dist (z.1 : E3) z.2.1 ∧
      dist (z.1 : E3) z.2.1 ≤ b ∧ R z.2.2 ((z.1 : E3) - z.2.1) = 0} := by
  have hdc : Continuous fun z : E × (E3 × ℝ) => dist (z.1 : E3) z.2.1 := by fun_prop
  have hp : Continuous fun z : E × (E3 × ℝ) => (z.2.2, (z.1 : E3) - z.2.1) := by fun_prop
  have hR : Continuous fun z : E × (E3 × ℝ) => R z.2.2 ((z.1 : E3) - z.2.1) := R_cont.comp hp
  have h1 : IsClosed {z : E × (E3 × ℝ) | a ≤ dist (z.1 : E3) z.2.1} :=
    isClosed_le continuous_const hdc
  have h2 : IsClosed {z : E × (E3 × ℝ) | dist (z.1 : E3) z.2.1 ≤ b} :=
    isClosed_le hdc continuous_const
  have h3 : IsClosed {z : E × (E3 × ℝ) | R z.2.2 ((z.1 : E3) - z.2.1) = 0} :=
    isClosed_eq hR continuous_const
  have e := h1.inter (h2.inter h3)
  convert e using 1

lemma Z_meas (E : Set E3) (hE : IsCompact E) (hEfin : μH[1] E < ∞) (M : ℕ) :
    MeasurableSet (Z E M) := by
  have : IsFiniteMeasure ((μH[1] : Measure E3).restrict E) := ⟨by simpa using hEfin⟩
  have : CompactSpace E := isCompact_iff_compactSpace.1 hE
  have e : Z E M = Prod.fst ⁻¹' E ∩ ((⋂ q : ℚ, ⋂ _ : 0 < q, {p : E3 × ℝ |
      (μH[1] : Measure E3).restrict E {y | |R p.2 (y - p.1)| < q} ≤ ENNReal.ofReal (M * q)}) ∩
      ⋂ k : ℕ, {p : E3 × ℝ | ∃ y ∈ E, 1 / ((k : ℝ) + 1) ≤ dist y p.1 ∧
        dist y p.1 ≤ 1 / ((M : ℝ) + 1) ∧ R p.2 (y - p.1) = 0}ᶜ) := by
    ext p
    simp only [Z, mem_inter_iff, mem_iInter, mem_compl_iff, mem_ofPred_eq, mem_preimage]
  rw [e]
  refine MeasurableSet.inter (hE.measurableSet.preimage measurable_fst) (MeasurableSet.inter ?_ ?_)
  · refine MeasurableSet.iInter fun q => MeasurableSet.iInter fun _ => ?_
    have hS : MeasurableSet {z : (E3 × ℝ) × E3 | |R z.1.2 (z.2 - z.1.1)| < q} := by
      apply IsOpen.measurableSet
      refine isOpen_lt ?_ continuous_const
      exact (R_cont.comp (by fun_prop : Continuous fun z : (E3 × ℝ) × E3 =>
        (z.1.2, z.2 - z.1.1))).abs
    exact measurableSet_le (measurable_measure_prodMk_left hS) measurable_const
  · refine MeasurableSet.iInter fun k => MeasurableSet.compl ?_
    apply IsClosed.measurableSet
    have hC := closedC E (1 / ((k : ℝ) + 1)) (1 / ((M : ℝ) + 1))
    convert isClosedMap_snd_of_compactSpace _ hC using 1
    ext p
    constructor
    · rintro ⟨y, hy, h⟩
      exact ⟨(⟨y, hy⟩, p), h, rfl⟩
    · rintro ⟨⟨⟨y, hy⟩, p'⟩, h, rfl⟩
      exact ⟨y, hy, h⟩

lemma Z_null (E : Set E3) (hE : IsCompact E) (hEfin : μH[1] E < ∞) (hU : PurelyUnrectifiable E)
    (M : ℕ) : ∀ᵐ θ : ℝ, (μH[1] : Measure E3).restrict E {x | (x, θ) ∈ Z E M} = 0 := by
  set μ := (μH[1] : Measure E3).restrict E with hμ
  have : IsFiniteMeasure μ := ⟨by simpa [hμ] using hEfin⟩
  have hZ := Z_meas E hE hEfin M
  set η : ℝ := 1 / (10000000 * (2 * M + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hM1 : (0:ℝ) < 2 * M + 1 := by positivity
  have hη1 : η ≤ 1 := by
    rw [hη, div_le_one (by positivity)]
    have : (0:ℝ) ≤ M := by positivity
    linarith
  have hMη : (2 * M) * η ≤ 1 / 10000000 := by
    rw [hη, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  let s : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hs0 : ∀ n, 0 < s n := fun n => by positivity
  have hs1 : ∀ n, s n ≤ 1 := fun n => by
    simp only [s]
    rw [div_le_one (by positivity)]
    linarith [(by positivity : (0:ℝ) ≤ n)]
  let W : ℕ → Set (E3 × ℝ) := fun n => Z E M ∩
    {p | volume (Prod.mk p ⁻¹' {z : (E3 × ℝ) × ℝ | |z.2 - z.1.2| ≤ 2 * s n ∧ (z.1.1, z.2) ∉ Z E M})
      ≤ ENNReal.ofReal (η * s n / 2)}
  have hWm : ∀ n, MeasurableSet (W n) := by
    intro n
    refine hZ.inter (measurableSet_le (measurable_measure_prodMk_left ?_) measurable_const)
    have e : {z : (E3 × ℝ) × ℝ | |z.2 - z.1.2| ≤ 2 * s n ∧ (z.1.1, z.2) ∉ Z E M} =
        {z : (E3 × ℝ) × ℝ | |z.2 - z.1.2| ≤ 2 * s n} ∩
          ((fun z : (E3 × ℝ) × ℝ => (z.1.1, z.2)) ⁻¹' Z E M)ᶜ := by
      ext z
      simp only [mem_inter_iff, mem_compl_iff, mem_ofPred_eq, mem_preimage]
    rw [e]
    refine MeasurableSet.inter ?_ ?_
    · exact (isClosed_le (by fun_prop) continuous_const).measurableSet
    · exact (hZ.preimage (by fun_prop : Measurable fun z : (E3 × ℝ) × ℝ => (z.1.1, z.2))).compl
  have hWnull : ∀ n, (μ.prod volume) (W n) = 0 := by
    intro n
    rw [Measure.prod_apply_symm (hWm n)]
    refine (lintegral_congr fun θ => ?_).trans lintegral_zero
    set A : Set E3 := (fun x => (x, θ)) ⁻¹' W n with hAdef
    have hAE : A ⊆ E := fun x hx => hx.1.1
    have hAm : MeasurableSet A := (hWm n).preimage (by fun_prop)
    rw [hμ, Measure.restrict_eq_self _ hAE]
    refine core E A hU hEfin hAE hAm θ (s n) (2 * M) η (1 / ((M : ℝ) + 1)) (hs0 n) (hs1 n)
      (by positivity) hη0.le hη1 (by positivity) hMη ?_
    intro x hx
    have hx2 : volume (closedBall θ (2 * s n) \ (Prod.mk x ⁻¹' Z E M))
        ≤ ENNReal.ofReal (η * s n / 2) := by
      refine le_trans (measure_mono ?_) hx.2
      rintro t ⟨ht, htZ⟩
      exact ⟨by simpa [Real.dist_eq] using ht, htZ⟩
    have hSm : MeasurableSet (closedBall θ (2 * s n) ∩ (Prod.mk x ⁻¹' Z E M)) :=
      measurableSet_closedBall.inter (hZ.preimage (by fun_prop))
    have hpos : ENNReal.ofReal (η * s n / 2) ≠ 0 := by
      have := hs0 n
      exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
    obtain ⟨K, hKs, hKc, hKv⟩ := hSm.exists_isCompact_sdiff_lt
      (μ := volume) ((measure_mono inter_subset_left).trans_lt measure_closedBall_lt_top).ne hpos
    refine ⟨K, hKc, hKs.trans inter_subset_left, ?_, ?_, ?_⟩
    · have hsub : closedBall θ (2 * s n) \ K ⊆ (closedBall θ (2 * s n) \ (Prod.mk x ⁻¹' Z E M)) ∪
          ((closedBall θ (2 * s n) ∩ (Prod.mk x ⁻¹' Z E M)) \ K) := by
        rintro t ⟨ht, htK⟩
        by_cases h : t ∈ Prod.mk x ⁻¹' Z E M
        · exact Or.inr ⟨⟨ht, h⟩, htK⟩
        · exact Or.inl ⟨ht, h⟩
      refine (measure_mono hsub).trans ((measure_union_le _ _).trans
        ((add_le_add hx2 hKv.le).trans ?_))
      have := hs0 n
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · intro t ht w hw
      have hz := (hKs ht).2
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show w < 2 * w by linarith)
      have hq0 : (0:ℚ) < q := by exact_mod_cast hw.trans hq1
      refine (measure_mono ?_).trans ((hz.2.1 q hq0).trans (ENNReal.ofReal_le_ofReal ?_))
      · intro y hy
        exact lt_trans hy hq1
      · have : (0:ℝ) ≤ M := by positivity
        nlinarith
    · intro t ht y hy hyx hd h0
      have hz := (hKs ht).2
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (dist_pos.2 hyx)
      exact hz.2.2 k ⟨y, hy, hk.le, hd, h0⟩
  have hWU : (μ.prod volume) (⋃ n, W n) = 0 := measure_iUnion_null hWnull
  have h1 := Measure.measure_ae_null_of_prod_null hWU
  have hZ0 : (μ.prod volume) (Z E M) = 0 := by
    rw [Measure.measure_prod_null hZ]
    filter_upwards [h1] with x hx
    have hTm : MeasurableSet (Prod.mk x ⁻¹' Z E M) := hZ.preimage (by fun_prop)
    have hd := Besicovitch.ae_tendsto_measure_inter_div_of_measurableSet volume hTm.compl
    have hsub : (Prod.mk x ⁻¹' Z E M) ⊆ (Prod.mk x ⁻¹' ⋃ n, W n) ∪
        {θ | ¬ Tendsto (fun r => volume ((Prod.mk x ⁻¹' Z E M)ᶜ ∩ closedBall θ r) /
          volume (closedBall θ r)) (𝓝[>] 0) (𝓝 (((Prod.mk x ⁻¹' Z E M)ᶜ).indicator 1 θ))} := by
      intro θ hθ
      by_cases ht : Tendsto (fun r => volume ((Prod.mk x ⁻¹' Z E M)ᶜ ∩ closedBall θ r) /
          volume (closedBall θ r)) (𝓝[>] 0) (𝓝 (((Prod.mk x ⁻¹' Z E M)ᶜ).indicator 1 θ))
      swap
      · exact Or.inr ht
      left
      rw [indicator_of_notMem (by simpa using hθ)] at ht
      have hsn : Tendsto (fun n => 2 * s n) atTop (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun n => ?_⟩
        · simpa [s] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
        · have := hs0 n
          simp only [mem_Ioi]; positivity
      have hev := (ht.comp hsn).eventually
        (gt_mem_nhds (ENNReal.ofReal_pos.2 (by positivity : 0 < η / 8)))
      obtain ⟨n, hn⟩ := hev.exists
      have hsn0 := hs0 n
      simp only [Function.comp, Real.volume_closedBall] at hn
      have h2 := (ENNReal.div_le_iff (by simpa using hsn0) ENNReal.ofReal_ne_top).1 hn.le
      rw [← ENNReal.ofReal_mul (by positivity)] at h2
      refine mem_iUnion.2 ⟨n, hθ, ?_⟩
      refine le_trans (measure_mono ?_) (h2.trans (ENNReal.ofReal_le_ofReal (by linarith)))
      rintro t ⟨ht1, ht2⟩
      exact ⟨ht2, by simpa [Real.dist_eq] using ht1⟩
    exact measure_mono_null hsub (measure_union_null hx (ae_iff.1 hd))
  rw [Measure.prod_apply_symm hZ, lintegral_eq_zero_iff (measurable_measure_prodMk_right hZ)] at hZ0
  filter_upwards [hZ0] with θ hθ
  exact hθ

lemma main (E : Set E3) (hE : IsCompact E) (hEfin : μH[1] E < ∞) (hU : PurelyUnrectifiable E) :
    ∀ᵐ θ : ℝ, volume (R θ '' E) = 0 := by
  set μ := (μH[1] : Measure E3).restrict E with hμ
  have : IsFiniteMeasure μ := ⟨by simpa [hμ] using hEfin⟩
  filter_upwards [ae_all_iff.2 (Z_null E hE hEfin hU)] with θ hθ
  have hRm : Measurable (R θ) := (R_lipschitz θ).continuous.measurable
  have h1 := fibre_null E hEfin (R θ) 2 (R_lipschitz θ)
  have h2 := ae_iff.1 (density_bound (μ.map (R θ)))
  have h3 : ∀ M, volume (R θ '' {x | (x, θ) ∈ Z E M}) = 0 := by
    intro M
    have h4 := hθ M
    rw [Measure.restrict_eq_self _ (show {x | (x, θ) ∈ Z E M} ⊆ E from fun x hx => hx.1)] at h4
    rw [← hausdorffMeasure_real]
    refine le_antisymm ?_ zero_le
    refine ((R_lipschitz θ).hausdorffMeasure_image_le zero_le_one _).trans ?_
    rw [h4, mul_zero]
  refine measure_mono_null ?_ (measure_union_null (measure_iUnion_null h3)
    (measure_union_null h1 h2))
  rintro _ ⟨x, hx, rfl⟩
  by_cases hf : {y ∈ E | R θ y = R θ x}.Infinite
  · exact Or.inr (Or.inl hf)
  by_cases hd : ∃ M : ℕ, ∀ q : ℝ, 0 < q →
      μ.map (R θ) (closedBall (R θ x) q) ≤ ENNReal.ofReal (M * q)
  swap
  · exact Or.inr (Or.inr hd)
  left
  obtain ⟨M₁, hM₁⟩ := hd
  have hfin : {y ∈ E | R θ y = R θ x}.Finite := not_infinite.1 hf
  have hiso : ∃ M₂ : ℕ, ∀ y ∈ E, R θ y = R θ x → y ≠ x → 1 / ((M₂ : ℝ) + 1) < dist y x := by
    have hcl : IsClosed ({y ∈ E | R θ y = R θ x} \ {x}) := (hfin.sdiff).isClosed
    have hnot : x ∈ ({y ∈ E | R θ y = R θ x} \ {x})ᶜ := fun h => h.2 rfl
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hcl.isOpen_compl x hnot
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    refine ⟨k, fun y hy hyR hyx => ?_⟩
    by_contra hc
    push Not at hc
    exact hball (mem_ball.2 (hc.trans_lt hk)) ⟨⟨hy, hyR⟩, hyx⟩
  obtain ⟨M₂, hM₂⟩ := hiso
  refine mem_iUnion.2 ⟨max M₁ M₂, x, ⟨hx, ?_, ?_⟩, rfl⟩
  · intro q hq
    have hq' : (0:ℝ) < q := by exact_mod_cast hq
    have h5 := hM₁ q hq'
    rw [Measure.map_apply hRm measurableSet_closedBall] at h5
    refine (measure_mono ?_).trans (h5.trans (ENNReal.ofReal_le_ofReal ?_))
    · intro y hy
      have hy' : |R θ (y - x)| < q := hy
      rw [R_sub] at hy'
      rw [mem_preimage, mem_closedBall, Real.dist_eq]
      exact hy'.le
    · gcongr
      exact le_max_left _ _
  · rintro k ⟨y, hy, hy1, hy2, hy3⟩
    dsimp only at hy1 hy2 hy3
    have hyx : y ≠ x := by
      rintro rfl
      rw [dist_self] at hy1
      have : (0:ℝ) < 1 / ((k:ℝ) + 1) := by positivity
      linarith
    rw [R_sub, sub_eq_zero] at hy3
    have h6 := hM₂ y hy hy3 hyx
    have h7 : 1 / (((max M₁ M₂ : ℕ) : ℝ) + 1) ≤ 1 / ((M₂ : ℝ) + 1) := by
      gcongr
      exact le_max_right _ _
    linarith

/-! ### The statement -/

/-- The curve `γ(θ) = (cos 2πθ, sin 2πθ, 1)/√2` on the unit sphere of `ℝ³`. -/
noncomputable def γ (θ : ℝ) : E3 :=
  (1 / √2) • !₂[Real.cos (2 * Real.pi * θ), Real.sin (2 * Real.pi * θ), 1]

/-- The projection `ρ_θ(x) = x · γ(θ)`. -/
noncomputable def ρ (θ : ℝ) (x : E3) : ℝ := ⟪x, γ θ⟫

/-- Restricted Besicovitch–Federer projection problem (survey on Favard length and rectifiability,
arXiv:2610.35502, Problem 5.6, answered in the affirmative): if `E ⊆ ℝ³` is a compact purely
`1`-unrectifiable set with `0 < ℋ¹(E) < ∞`, then `ℋ¹(ρ_θ(E)) = 0` for `ℋ¹`-a.e. `θ ∈ [0,1)`. -/
def Statement : Prop :=
  ∀ E : Set E3, IsCompact E → PurelyUnrectifiable E → 0 < μH[1] E → μH[1] E < ∞ →
    ∀ᵐ θ ∂((μH[1] : Measure ℝ).restrict (Ico 0 1)), μH[1] (ρ θ '' E) = 0

theorem solution : Statement := by
  intro E hE hU _ hfin
  rw [hausdorffMeasure_real]
  refine ae_restrict_of_ae ?_
  filter_upwards [main E hE hfin hU] with θ hθ
  have hρ : ∀ x, ρ θ x = (1 / √2) * R θ x := by
    intro x
    unfold ρ γ R
    rw [inner_smul_right]
    simp only [PiLp.inner_apply, Fin.sum_univ_three]
    simp
    ring
  have himg : ρ θ '' E = (fun t : ℝ => (1 / √2) * t) '' (R θ '' E) := by
    rw [image_image]
    exact image_congr fun x _ => hρ x
  have hL : LipschitzWith (Real.toNNReal (1 / √2)) fun t : ℝ => (1 / √2) * t := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, Real.coe_toNNReal _ (by positivity),
      abs_of_nonneg (by positivity : 0 ≤ 1 / √2)]
  rw [himg, ← hausdorffMeasure_real]
  rw [← hausdorffMeasure_real] at hθ
  refine le_antisymm ((hL.hausdorffMeasure_image_le zero_le_one _).trans ?_) zero_le
  rw [hθ, mul_zero]

end Swarm
