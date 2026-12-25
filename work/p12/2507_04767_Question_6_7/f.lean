
/-! ### The tangent angle of a convex curve -/

lemma IsConvexCurve.lip {C : ℝ → ℂ} (h : IsConvexCurve C) : LipschitzWith 1 C := by
  have key : ∀ x y : ℝ, x ≤ y → edist (C x) (C y) ≤ edist x y := by
    intro x y hxy
    have h1 := eVariationOn.edist_le C (s := univ ∩ Icc x y)
      ⟨mem_univ _, left_mem_Icc.2 hxy⟩ ⟨mem_univ _, right_mem_Icc.2 hxy⟩
    rw [h.unitSpeed (mem_univ x) (mem_univ y)] at h1
    refine h1.trans ?_
    rw [edist_comm, edist_dist, Real.dist_eq, abs_of_nonneg (by linarith)]
    simp
  intro x y
  rw [ENNReal.coe_one, one_mul]
  rcases le_total x y with hxy | hxy
  · exact key x y hxy
  · rw [edist_comm, edist_comm x y]; exact key y x hxy

lemma deriv_ii {C : ℝ → ℂ} (h : LipschitzWith 1 C) (a b : ℝ) :
    IntervalIntegrable (deriv C) volume a b := by
  rw [intervalIntegrable_iff]
  refine IntegrableOn.of_bound (by simp) (measurable_deriv C).aestronglyMeasurable 1 ?_
  exact Eventually.of_forall fun q => by simpa using norm_deriv_le_of_lipschitz (x₀ := q) h

lemma lip_ftc {C : ℝ → ℂ} (h : LipschitzWith 1 C) (a b : ℝ) :
    ∫ q in a..b, deriv C q = C b - C a := by
  have key : ∀ L : ℂ →L[ℝ] ℝ, L (∫ q in a..b, deriv C q) = L (C b - C a) := by
    intro L
    rw [← L.intervalIntegral_comp_comm (deriv_ii h a b)]
    have h1 : AbsolutelyContinuousOnInterval (fun q => L (C q)) a b :=
      ((L.lipschitzWith.comp h).lipschitzOnWith).absolutelyContinuousOnInterval
    have h2 := h1.integral_deriv_eq_sub
    rw [map_sub, ← h2]
    apply intervalIntegral.integral_congr_ae
    filter_upwards [h.ae_differentiableAt_real] with q hq _
    exact ((L.hasFDerivAt.comp_hasDerivAt q hq.hasDerivAt).deriv).symm
  exact Complex.ext (key Complex.reCLM) (key Complex.imCLM)

lemma IsConvexCurve.norm_deriv {C : ℝ → ℂ} (h : IsConvexCurve C) :
    ∀ᵐ q : ℝ, ‖deriv C q‖ = 1 := by
  have hL := h.lip
  have hle : ∀ q, ‖deriv C q‖ ≤ 1 := fun q => by
    simpa using norm_deriv_le_of_lipschitz (x₀ := q) hL
  have hii := fun a b => (deriv_ii hL a b).norm
  set Φ : ℝ → ℝ := fun x => ∫ q in (0:ℝ)..x, ‖deriv C q‖ with hΦ
  have hΦs : ∀ x y, Φ y - Φ x = ∫ q in x..y, ‖deriv C q‖ := fun x y =>
    intervalIntegral.integral_interval_sub_left (hii _ _) (hii _ _)
  have hΦm : Monotone Φ := by
    intro x y hxy
    have := intervalIntegral.integral_nonneg (μ := volume) hxy
      (fun q _ => norm_nonneg (deriv C q))
    rw [← hΦs] at this; linarith
  have hCΦ : ∀ x y, x ≤ y → edist (C y) (C x) ≤ edist (Φ y) (Φ x) := by
    intro x y hxy
    rw [edist_dist, edist_dist, dist_eq_norm, Real.dist_eq, abs_of_nonneg
      (sub_nonneg.2 (hΦm hxy)), ← lip_ftc hL, hΦs]
    exact ENNReal.ofReal_le_ofReal (intervalIntegral.norm_integral_le_integral_norm hxy)
  have hlen : ∀ x y, x ≤ y → y - x ≤ ∫ q in x..y, ‖deriv C q‖ := by
    intro x y hxy
    have h1 := h.unitSpeed (mem_univ x) (mem_univ y)
    have h2 : eVariationOn C (univ ∩ Icc x y) ≤ eVariationOn Φ (univ ∩ Icc x y) := by
      unfold eVariationOn
      apply iSup_mono
      intro p
      apply Finset.sum_le_sum
      intro i _
      exact hCΦ _ _ (p.2.2.1 (Nat.le_succ i))
    have h4 := (hΦm.monotoneOn (univ ∩ Icc x y)).eVariationOn_eq
      (a := x) (b := y) ⟨mem_univ _, left_mem_Icc.2 hxy⟩ ⟨mem_univ _, right_mem_Icc.2 hxy⟩
    rw [show (univ ∩ Icc x y) ∩ Icc x y = univ ∩ Icc x y by simp] at h4
    rw [h1, h4, hΦs, ENNReal.ofReal_le_ofReal_iff
      (intervalIntegral.integral_nonneg hxy fun q _ => norm_nonneg _)] at h2
    simpa using h2
  have hn : ∀ n : ℕ, ∀ᵐ q : ℝ, q ∈ Ioc (-(n:ℝ)) n → ‖deriv C q‖ = 1 := by
    intro n
    have hnn : -(n:ℝ) ≤ n := by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have h0 : ∫ q in (-(n:ℝ))..n, (1 - ‖deriv C q‖) = 0 := by
      apply le_antisymm
      · rw [intervalIntegral.integral_sub intervalIntegrable_const (hii _ _)]
        have := hlen _ _ hnn
        simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one]
        linarith
      · exact intervalIntegral.integral_nonneg hnn fun q _ => sub_nonneg.2 (hle q)
    have h1 := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hnn
      (Eventually.of_forall fun q => sub_nonneg.2 (hle q))
      (intervalIntegrable_const.sub (hii _ _))).1 h0
    filter_upwards [(ae_restrict_iff' measurableSet_Ioc).1 h1] with q hq hq2
    have := hq hq2
    simp only [Pi.zero_apply] at this
    linarith
  filter_upwards [ae_all_iff.2 hn] with q hq
  obtain ⟨n, hn⟩ := exists_nat_gt |q|
  have := abs_lt.1 hn
  exact hq n ⟨this.1, this.2.le⟩

lemma exists_lift {v : ℝ → ℂ} (hv : Continuous v) (h0 : ∀ q, v q ≠ 0) :
    ∃ A : ℝ → ℝ, Continuous A ∧ ∀ q, v q = (‖v q‖ : ℂ) * e (A q) := by
  have hn : ∀ q, ‖v q‖ ≠ 0 := fun q => norm_ne_zero_iff.2 (h0 q)
  have hmem : ∀ q, v q / (‖v q‖ : ℂ) ∈ Submonoid.unitSphere ℂ := by
    intro q
    apply mem_sphere_zero_iff_norm.2
    rw [norm_div, Complex.norm_real, norm_norm, div_self (hn q)]
  let f : C(ℝ, Circle) :=
    ⟨fun q => ⟨v q / (‖v q‖ : ℂ), hmem q⟩, by
      apply Continuous.subtype_mk
      exact hv.div (Complex.continuous_ofReal.comp hv.norm)
        fun q => Complex.ofReal_ne_zero.2 (hn q)⟩
  obtain ⟨F, ⟨-, hF⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f 0
    (Complex.arg (f 0)) (Circle.exp_arg (f 0))
  refine ⟨F, F.continuous, fun q => ?_⟩
  have h1 := congrArg (fun z : Circle => (z : ℂ)) (congrFun hF q)
  simp only [Function.comp, Circle.coe_exp] at h1
  have h2 : e (F q) = v q / (‖v q‖ : ℂ) := by rw [e]; exact h1
  rw [h2, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (hn q))]

lemma cross_polar (r s a b : ℝ) :
    cross ((r : ℂ) * e a) ((s : ℂ) * e b) = r * s * Real.sin (b - a) := by
  rw [← cross_e_e]; simp [cross]; ring

lemma periodic_inj {C : ℝ → ℂ} (hp : Function.Periodic C 1) (hi : InjOn C (Ico 0 1)) {a b : ℝ}
    (h1 : a < b) (h2 : b < a + 1) : C a ≠ C b := by
  intro he
  have hf : ∀ x, C (Int.fract x) = C x := by
    intro x
    have := hp.sub_int_mul_eq (x := x) ⌊x⌋
    rwa [mul_one] at this
  have h3 := hi ⟨Int.fract_nonneg a, Int.fract_lt_one a⟩ ⟨Int.fract_nonneg b, Int.fract_lt_one b⟩
    (by rw [hf, hf, he])
  obtain ⟨z, hz⟩ := Int.fract_eq_fract.1 h3
  have h4 : (z:ℝ) < 0 := by linarith
  have h5 : (-1:ℝ) < z := by linarith
  have h6 : z < 0 := by exact_mod_cast h4
  have h7 : -1 < z := by exact_mod_cast h5
  omega

/-- A continuous simple closed convex curve has a tangent angle: a nondecreasing function `Θ`
with `Θ (q + 1) = Θ q + 2π` and `C' = e^{iΘ}` almost everywhere. -/
lemma IsConvexCurve.exists_angle {C : ℝ → ℂ} (h : IsConvexCurve C) :
    ∃ Θ : ℝ → ℝ, Monotone Θ ∧ (∀ q, Θ (q + 1) = Θ q + 2 * Real.pi) ∧
      ∀ᵐ q : ℝ, deriv C q = e (Θ q) := by
  have hpi := Real.pi_pos
  obtain ⟨K, hKc, hKk, ⟨x₀, hx₀⟩, hfr, hleft⟩ := h.bounds
  have hCf : ∀ q, C q ∈ frontier K := fun q => hfr ▸ mem_range_self q
  have hCK : ∀ q, C q ∈ K := fun q => hKk.isClosed.frontier_subset (hCf q)
  have hCi : ∀ q, C q ∉ interior K := fun q => (hCf q).2
  set v : ℝ → ℂ := fun q => C q - x₀ with hv
  have hv0 : ∀ q, v q ≠ 0 := by
    intro q hq
    have : C q = x₀ := sub_eq_zero.1 hq
    exact hCi q (this ▸ hx₀)
  have hvp : ∀ q, 0 < ‖v q‖ := fun q => norm_pos_iff.2 (hv0 q)
  obtain ⟨A, hAc, hA⟩ := exists_lift (v := v) (h.continuous.sub continuous_const) hv0
  -- points on the same ray coincide
  have hray' : ∀ a b, e (A a) = e (A b) → ¬ ‖v a‖ < ‖v b‖ := by
    intro a b hab hlt
    apply hCi a
    apply hKc.openSegment_interior_closure_subset_interior hx₀ (subset_closure (hCK b))
    have hb := hvp b
    refine ⟨1 - ‖v a‖ / ‖v b‖, ‖v a‖ / ‖v b‖, sub_pos.2 ((div_lt_one hb).2 hlt),
      div_pos (hvp a) hb, by ring, ?_⟩
    have h1 : C b = x₀ + v b := by simp [hv]
    have h2 : C a = x₀ + v a := by simp [hv]
    have h3 : (‖v b‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb.ne'
    have h4 : (((‖v a‖ / ‖v b‖ : ℝ)) : ℂ) * v b = v a := by
      have hb' := hA b
      have ha' := hA a
      rw [hab] at ha'
      have h5 : ((‖v a‖ : ℂ) / (‖v b‖ : ℂ)) * (‖v b‖ : ℂ) = (‖v a‖ : ℂ) := div_mul_cancel₀ _ h3
      push_cast
      linear_combination ((‖v a‖ : ℂ) / (‖v b‖ : ℂ)) * hb' - ha' + e (A b) * h5
    rw [Complex.real_smul, Complex.real_smul, h1, h2]
    push_cast at h4 ⊢
    linear_combination h4
  have hray : ∀ a b, e (A a) = e (A b) → C a = C b := by
    intro a b hab
    have h1 : ‖v a‖ = ‖v b‖ := le_antisymm (not_lt.1 (hray' b a hab.symm)) (not_lt.1 (hray' a b hab))
    have : v a = v b := by
      have h2 := hA a
      rwa [hab, h1, ← hA b] at h2
    exact sub_left_injective this
  set D : Set ℝ := {q | DifferentiableAt ℝ C q ∧ ‖deriv C q‖ = 1} with hD
  have hDae : ∀ᵐ q : ℝ, q ∈ D := by
    filter_upwards [h.lip.ae_differentiableAt_real, h.norm_deriv] with q h1 h2
    exact ⟨h1, h2⟩
  have hDd : Dense D := Measure.dense_of_ae hDae
  -- the interior point is strictly to the left of every tangent
  have hstrict : ∀ q ∈ D, 0 < cross (v q) (deriv C q) := by
    intro q hq
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hx₀
    obtain ⟨r, hr, hb⟩ := hx₀
    have hm : x₀ + ((r/2 : ℝ) : ℂ) * (Complex.I * deriv C q) * (-1) ∈ K := by
      apply hb
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      simp only [norm_neg, norm_mul, Complex.norm_I, hq.2, Complex.norm_real, Real.norm_eq_abs,
        norm_one]
      rw [abs_of_pos (by positivity)]; linarith
    have h1 := hleft q _ hq.1.hasDerivAt _ hm
    have h2 : (deriv C q).re ^ 2 + (deriv C q).im ^ 2 = 1 := by
      have := Complex.sq_norm (deriv C q)
      rw [hq.2, Complex.normSq_apply] at this
      linarith
    have h3 : cross (deriv C q) (x₀ + ((r/2 : ℝ) : ℂ) * (Complex.I * deriv C q) * (-1) - C q)
        = cross (v q) (deriv C q) - r / 2 * ((deriv C q).re ^ 2 + (deriv C q).im ^ 2) := by
      simp [hv, cross]; ring
    rw [h3, h2] at h1
    linarith
  -- the position angle increases
  have hne : ∀ q s : ℝ, 0 < s → s < 1 → A (q + s) - A q ≠ 0 := by
    intro q s h0 h1 heq
    exact periodic_inj h.periodic h.simple (show q < q + s by linarith) (by linarith)
      (hray q (q + s) (by rw [sub_eq_zero.1 heq]))
  obtain ⟨q₀, hq₀⟩ := hDd.nonempty
  obtain ⟨s₀, hs0, hs1, hs2⟩ : ∃ s, 0 < s ∧ s < 1 ∧ 0 < A (q₀ + s) - A q₀ := by
    have hd : HasDerivAt (fun y => cross (v q₀) (v y)) (cross (v q₀) (deriv C q₀)) q₀ := by
      refine (cross_hasDeriv (hasDerivAt_const q₀ (v q₀))
        (hq₀.1.hasDerivAt.sub_const x₀)).congr_deriv ?_
      simp [cross]
    have h1 := (hasDerivAt_iff_tendsto_slope.1 hd).eventually (lt_mem_nhds (hstrict q₀ hq₀))
    have h2 : ∀ᶠ y in 𝓝[>] q₀, 0 < slope (fun y => cross (v q₀) (v y)) q₀ y :=
      h1.filter_mono (nhdsWithin_mono _ fun y hy => ne_of_gt hy)
    have h3 : ∀ᶠ y in 𝓝[>] q₀, A q₀ - Real.pi < A y :=
      (hAc.continuousAt.eventually (lt_mem_nhds (by linarith))).filter_mono nhdsWithin_le_nhds
    have h4 : ∀ᶠ y in 𝓝[>] q₀, y < q₀ + 1 :=
      (gt_mem_nhds (by linarith : q₀ < q₀ + 1)).filter_mono nhdsWithin_le_nhds
    obtain ⟨y, y2, y3, y4, y5⟩ := (h2.and (h3.and (h4.and self_mem_nhdsWithin))).exists
    have y5' : q₀ < y := y5
    refine ⟨y - q₀, by linarith, by linarith, ?_⟩
    rw [add_sub_cancel]
    rw [slope_def_field] at y2
    have h5 : cross (v q₀) (v q₀) = 0 := by simp [cross]; ring
    rw [h5, sub_zero] at y2
    have h6 : 0 < cross (v q₀) (v y) := by
      have := mul_pos y2 (sub_pos.2 y5')
      rwa [div_mul_cancel₀ _ (sub_pos.2 y5').ne'] at this
    rw [hA q₀, hA y, cross_polar] at h6
    have h7 : 0 < Real.sin (A y - A q₀) :=
      (pos_iff_pos_of_mul_pos h6).1 (mul_pos (hvp _) (hvp _))
    by_contra hcon
    have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 hcon) (by linarith)
    linarith
  have hAinc : ∀ a b : ℝ, a < b → b < a + 1 → A a < A b := by
    intro a b hab hb
    by_contra hcon
    have hpre : IsPreconnected ((univ : Set ℝ) ×ˢ Ioo (0:ℝ) 1) :=
      isPreconnected_univ.prod isPreconnected_Ioo
    have hcont : Continuous fun z : ℝ × ℝ => A (z.1 + z.2) - A z.1 :=
      (hAc.comp (continuous_fst.add continuous_snd)).sub (hAc.comp continuous_fst)
    have := hpre.intermediate_value (a := (a, b - a)) (b := (q₀, s₀))
      ⟨mem_univ _, by simpa using hab, by simp only; linarith⟩ ⟨mem_univ _, hs0, hs1⟩
      hcont.continuousOn
    obtain ⟨z, hz, hz0⟩ := this (show (0:ℝ) ∈ Icc _ _ from
      ⟨by simp only [add_sub_cancel]; linarith, hs2.le⟩)
    exact hne z.1 z.2 hz.2.1 hz.2.2 hz0
  have hAp : ∀ q, A (q + 1) = A q + 2 * Real.pi := by
    intro q
    have h1 : e (A (q + 1)) = e (A q) := by
      have h2 := hA (q + 1)
      have h3 : v (q + 1) = v q := by simp only [hv, h.periodic q]
      rw [h3] at h2
      have h4 := h2.symm.trans (hA q)
      exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (hvp q).ne') h4
    have h5 : A q < A (q + 1) :=
      (hAinc q (q + 1/2) (by linarith) (by linarith)).trans
        (hAinc _ _ (by linarith) (by linarith))
    obtain ⟨n, hn⟩ : ∃ n : ℤ, A (q + 1) = A q + n * (2 * Real.pi) := by
      unfold e at h1
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h1
      refine ⟨n, ?_⟩
      have := congrArg Complex.im hn
      simpa using this
    have hn1 : 1 ≤ n := by
      have : 0 < (n:ℝ) * (2 * Real.pi) := by linarith
      have : (0:ℝ) < n := pos_of_mul_pos_left this (by positivity)
      have : 0 < n := by exact_mod_cast this
      omega
    rcases hn1.eq_or_lt with h6 | h6
    · rw [hn, ← h6]; simp
    · exfalso
      have h7 : (2:ℝ) ≤ n := by exact_mod_cast h6
      obtain ⟨b, hb, hbe⟩ := intermediate_value_Ioo (show q ≤ q + 1 by linarith) hAc.continuousOn
        (show A q + 2 * Real.pi ∈ Ioo (A q) (A (q + 1)) by
          rw [hn]; constructor <;> nlinarith)
      exact periodic_inj h.periodic h.simple hb.1 hb.2 (hray q b (by rw [hbe, e_two_pi]))
  have hAlong : ∀ a b : ℝ, a + 1 ≤ b → A a + 2 * Real.pi ≤ A b := by
    have hAm : Monotone A := by
      have hn : ∀ (n : ℕ) (a b : ℝ), a ≤ b → b < a + n → A a ≤ A b := by
        intro n
        induction n with
        | zero => intro a b h1 h2; simp at h2; linarith
        | succ n ih =>
          intro a b h1 h2
          push_cast at h2
          rcases lt_or_ge b (a + 1) with h3 | h3
          · rcases h1.eq_or_lt with rfl | h4
            · exact le_rfl
            · exact (hAinc a b h4 h3).le
          · have := ih (a + 1) b h3 (by linarith)
            rw [hAp] at this; linarith
      intro a b hab
      obtain ⟨n, hn'⟩ := exists_nat_gt (b - a)
      exact hn n a b hab (by linarith)
    intro a b hab
    rw [← hAp]; exact hAm hab
  -- the tangent angle at the points of differentiability
  set T : ℝ → ℝ := fun q => A q + (deriv C q * e (-A q)).arg with hT
  have hTD : ∀ q ∈ D, deriv C q = e (T q) ∧ A q < T q ∧ T q < A q + Real.pi := by
    intro q hq
    have hee : e (A q) * e (-A q) = 1 := by rw [← e_add]; simp [e]
    set z := deriv C q * e (-A q) with hz
    have hzn : ‖z‖ = 1 := by rw [hz, norm_mul, norm_e, hq.2, one_mul]
    have hze : e z.arg = z := by
      have := Complex.norm_mul_exp_arg_mul_I z
      rw [hzn] at this
      simpa [e] using this
    have hdz : deriv C q = e (T q) := by
      rw [hT]
      simp only
      rw [e_add, ← hz, hze, hz]
      linear_combination (-(deriv C q)) * hee
    have h1 := hstrict q hq
    have h2 : cross (v q) (deriv C q) = ‖v q‖ * 1 * Real.sin (T q - A q) := by
      rw [← cross_polar, ← hA q, hdz]; simp
    rw [h2, mul_one] at h1
    have h3 : 0 < Real.sin (T q - A q) := pos_of_mul_pos_right h1 (norm_nonneg _)
    have h4 : T q - A q = z.arg := by simp [hT, hz]
    rw [h4] at h3
    have h5 : 0 < z.arg := by
      by_contra hcon
      have := Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 hcon) (Complex.neg_pi_lt_arg z).le
      linarith
    have h6 : z.arg < Real.pi := by
      rcases (Complex.arg_le_pi z).eq_or_lt with h | h
      · rw [h, Real.sin_pi] at h3; exact absurd h3 (lt_irrefl _)
      · exact h
    exact ⟨hdz, by linarith, by linarith⟩
  have hTp : ∀ q, T (q + 1) = T q + 2 * Real.pi := by
    intro q
    have h1 : deriv C (q + 1) = deriv C q := by
      rw [← deriv_comp_add_const]
      congr 1
      exact funext h.periodic
    have h2 : e (-(A q + 2 * Real.pi)) = e (-A q) := by
      rw [← e_two_pi (-(A q + 2 * Real.pi))]; congr 1; ring
    simp only [hT, hAp, h1, h2]; ring
  have hDp : ∀ q, q + 1 ∈ D ↔ q ∈ D := by
    intro q
    have h0 : (fun x => C (x + 1)) = C := funext h.periodic
    have h1 : deriv C (q + 1) = deriv C q := by
      rw [← deriv_comp_add_const, h0]
    have h2 : DifferentiableAt ℝ C (q + 1) ↔ DifferentiableAt ℝ C q := by
      rw [← differentiableAt_comp_add_const, h0]
    simp only [hD, mem_ofPred_eq, h1, h2]
  have hTm : ∀ a ∈ D, ∀ b ∈ D, a ≤ b → T a ≤ T b := by
    intro a ha b hb hab
    obtain ⟨ea, a1, a2⟩ := hTD a ha
    obtain ⟨eb, b1, b2⟩ := hTD b hb
    rcases hab.eq_or_lt with rfl | hab
    · exact le_rfl
    rcases le_or_gt (a + 1) b with h1 | h1
    · linarith [hAlong a b h1]
    have hAab := hAinc a b hab h1
    by_contra hcon
    have hcon' := not_le.1 hcon
    have c1 := hleft a _ ha.1.hasDerivAt _ (hCK b)
    have c2 := hleft b _ hb.1.hasDerivAt _ (hCK a)
    have d1 : C b - C a = v b - v a := by simp [hv]
    have d2 : C a - C b = v a - v b := by simp [hv]
    rw [ea, d1, cross_sub_right, hA b, hA a] at c1
    rw [eb, d2, cross_sub_right, hA b, hA a] at c2
    have ce : ∀ t s x : ℝ, cross (e t) ((s : ℂ) * e x) = s * Real.sin (x - t) := by
      intro t s x; rw [← cross_e_e]; simp [cross]; ring
    simp only [ce] at c1 c2
    have s1 : 0 < Real.sin (T a - A a) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have s2 : 0 < Real.sin (T b - A a) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have s3 : 0 < Real.sin (A b - A a) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have s4 : 0 < Real.sin (T a - T b) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have n1 : Real.sin (A b - T a) = -Real.sin (T a - A b) := by rw [← Real.sin_neg]; congr 1; ring
    have n2 : Real.sin (A a - T a) = -Real.sin (T a - A a) := by rw [← Real.sin_neg]; congr 1; ring
    have n3 : Real.sin (A a - T b) = -Real.sin (T b - A a) := by rw [← Real.sin_neg]; congr 1; ring
    have n4 : Real.sin (A b - T b) = -Real.sin (T b - A b) := by rw [← Real.sin_neg]; congr 1; ring
    rw [n1, n2] at c1
    rw [n3, n4] at c2
    have ident : Real.sin (T a - A a) * Real.sin (T b - A b)
        - Real.sin (T b - A a) * Real.sin (T a - A b)
        = - (Real.sin (A b - A a) * Real.sin (T a - T b)) := by
      have x1 : T b - A b = (T b - A a) - (A b - A a) := by ring
      have x2 : T a - A b = (T a - A a) - (A b - A a) := by ring
      have x3 : T a - T b = (T a - A a) - (T b - A a) := by ring
      rw [x1, x2, x3, Real.sin_sub (T b - A a), Real.sin_sub (T a - A a) (A b - A a),
        Real.sin_sub (T a - A a) (T b - A a)]
      ring
    have p1 := mul_pos s3 s4
    have ra := hvp a
    have rb := hvp b
    -- r_a sin a ≥ r_b sin (a - c) and r_a sin b ≤ r_b sin (b - c)
    have q1 : ‖v b‖ * Real.sin (T a - A b) ≤ ‖v a‖ * Real.sin (T a - A a) := by linarith
    have q2 : ‖v a‖ * Real.sin (T b - A a) ≤ ‖v b‖ * Real.sin (T b - A b) := by linarith
    have q3 := mul_le_mul_of_nonneg_right q1 s2.le
    have q4 := mul_le_mul_of_nonneg_right q2 s1.le
    have q5 : ‖v b‖ * (Real.sin (T a - A a) * Real.sin (T b - A b)
        - Real.sin (T b - A a) * Real.sin (T a - A b)) ≥ 0 := by nlinarith
    rw [ident] at q5
    have := mul_pos rb p1
    linarith
  -- extension to all parameters
  have hne' : ∀ q, (T '' (D ∩ Iic q)).Nonempty := by
    intro q
    obtain ⟨d, hd, hd2⟩ := hDd.exists_lt q
    exact ⟨T d, d, ⟨hd, le_of_lt hd2⟩, rfl⟩
  have hbd : ∀ q, BddAbove (T '' (D ∩ Iic q)) := by
    intro q
    obtain ⟨d, hd, hd2⟩ := hDd.exists_gt q
    refine ⟨T d, ?_⟩
    rintro _ ⟨x, ⟨hx, hxq⟩, rfl⟩
    exact hTm x hx d hd (le_trans hxq (le_of_lt hd2))
  refine ⟨fun q => sSup (T '' (D ∩ Iic q)), ?_, ?_, ?_⟩
  · intro a b hab
    exact csSup_le_csSup (hbd b) (hne' a)
      (image_mono (inter_subset_inter_right _ (Iic_subset_Iic.2 hab)))
  · intro q
    simp only
    apply le_antisymm
    · apply csSup_le (hne' _)
      rintro _ ⟨x, ⟨hx, hxq⟩, rfl⟩
      have h1 : x - 1 ∈ D := (hDp (x - 1)).1 (by simpa using hx)
      have h2 := hTp (x - 1)
      rw [sub_add_cancel] at h2
      have h3 : x ≤ q + 1 := hxq
      have := le_csSup (hbd q) (mem_image_of_mem T ⟨h1, (by linarith : x - 1 ≤ q)⟩)
      linarith
    · rw [← le_sub_iff_add_le]
      apply csSup_le (hne' _)
      rintro _ ⟨x, ⟨hx, hxq⟩, rfl⟩
      have h3 : x ≤ q := hxq
      have := le_csSup (hbd (q + 1))
        (mem_image_of_mem T ⟨(hDp x).2 hx, (by linarith : x + 1 ≤ q + 1)⟩)
      rw [hTp] at this
      linarith
  · filter_upwards [hDae] with q hq
    rw [(hTD q hq).1]
    congr 1
    apply le_antisymm
    · exact le_csSup (hbd q) (mem_image_of_mem T ⟨hq, le_refl q⟩)
    · apply csSup_le (hne' _)
      rintro _ ⟨x, ⟨hx, hxq⟩, rfl⟩
      exact hTm x hx q hq hxq

/-- Affirmative answer to Question 6.7. -/
theorem solution : Statement := by
  intro C hC
  obtain ⟨Θ, hΘ, hΘp, hae⟩ := hC.exists_angle
  refine main_of_angle hC.periodic hΘ hΘp fun q => ?_
  rw [← lip_ftc hC.lip]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [hae] with r hr _
  exact hr
