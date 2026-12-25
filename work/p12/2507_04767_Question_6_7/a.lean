
/-! ### Curves with a smooth increasing angle function are billiard tables -/

lemma unitSpeed_of_deriv {γ : ℝ → ℂ} {v : ℝ → ℂ} (hd : ∀ q, HasDerivAt γ (v q) q)
    (hv : ∀ q, ‖v q‖ = 1) : HasUnitSpeedOn γ univ := by
  have hdiff : Differentiable ℝ γ := fun q => (hd q).differentiableAt
  have hL : LipschitzWith 1 γ := by
    apply lipschitzWith_of_nnNorm_deriv_le hdiff
    intro q
    rw [(hd q).deriv, ← NNReal.coe_le_coe]
    simp [hv q]
  have hbv : LocallyBoundedVariationOn γ univ := hL.locallyBoundedVariationOn univ
  set V : ℝ → ℝ := variationOnFromTo γ univ 0 with hV
  have hVsub : ∀ x y, V y - V x = variationOnFromTo γ univ x y := by
    intro x y
    have := variationOnFromTo.add hbv (mem_univ (0:ℝ)) (mem_univ x) (mem_univ y)
    simp only [hV]; linarith
  have hup : ∀ x y : ℝ, x ≤ y → eVariationOn γ (univ ∩ Icc x y) ≤ ENNReal.ofReal (y - x) := by
    intro x y hxy
    have h1 := (hL.lipschitzOnWith (s := univ)).comp_eVariationOn_le
      (g := (id : ℝ → ℝ)) (s := univ ∩ Icc x y) (fun _ _ => mem_univ _)
    have h2 := (monotone_id.monotoneOn (univ ∩ Icc x y)).eVariationOn_eq
      (a := x) (b := y) ⟨mem_univ _, left_mem_Icc.2 hxy⟩ ⟨mem_univ _, right_mem_Icc.2 hxy⟩
    have h3 : (univ ∩ Icc x y) ∩ Icc x y = univ ∩ Icc x y := by simp
    rw [h3] at h2
    refine h1.trans ?_
    rw [h2]; simp
  have hup' : ∀ x y : ℝ, x ≤ y → V y - V x ≤ y - x := by
    intro x y hxy
    rw [hVsub, variationOnFromTo.eq_of_le _ _ hxy]
    exact ENNReal.toReal_le_of_le_ofReal (by linarith) (hup x y hxy)
  have hlow : ∀ x y : ℝ, x ≤ y → ‖γ y - γ x‖ ≤ V y - V x := by
    intro x y hxy
    rw [hVsub, variationOnFromTo.eq_of_le _ _ hxy, ← dist_eq_norm, dist_edist]
    apply ENNReal.toReal_mono (hbv x y (mem_univ _) (mem_univ _))
    exact eVariationOn.edist_le γ ⟨mem_univ _, right_mem_Icc.2 hxy⟩ ⟨mem_univ _, left_mem_Icc.2 hxy⟩
  have hW : ∀ x, HasDerivAt (fun y => y - V y) 0 x := by
    intro x
    have hs := (hasDerivAt_iff_tendsto_slope.1 (hd x)).norm
    rw [hv x] at hs
    rw [hasDerivAt_iff_tendsto_slope]
    have h0 : Tendsto (fun y => 1 - ‖slope γ x y‖) (𝓝[≠] x) (𝓝 0) := by
      simpa using hs.const_sub 1
    apply squeeze_zero_norm' _ h0
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : y ≠ x := hy
    have hpos : 0 < |y - x| := abs_pos.2 (sub_ne_zero.2 hy')
    rw [slope_def_field, slope_def_module, norm_smul, norm_inv, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_div, div_le_iff₀ hpos, sub_mul, one_mul, mul_right_comm, inv_mul_cancel₀ hpos.ne', one_mul]
    rcases le_total x y with h | h
    · have a := hup' x y h
      have b := hlow x y h
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith : 0 ≤ y - x)]
      linarith
    · have a := hup' y x h
      have b := hlow y x h
      rw [norm_sub_rev] at b
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith : y - x ≤ 0)]
      linarith
  have hconst := is_const_of_deriv_eq_zero (fun x => (hW x).differentiableAt)
    (fun x => (hW x).deriv)
  rw [HasUnitSpeedOn, hasConstantSpeedOnWith_iff_ordered]
  intro x _ y _ hxy
  have h1 : x - V x = y - V y := hconst x y
  have h2 : (eVariationOn γ (univ ∩ Icc x y)).toReal = y - x := by
    rw [← variationOnFromTo.eq_of_le γ univ hxy, ← hVsub]; linarith
  rw [← ENNReal.ofReal_toReal (hbv x y (mem_univ _) (mem_univ _)), h2]
  simp

lemma cross_pos_of_angle {γ : ℝ → ℂ} {θ : ℝ → ℝ} (hθc : Continuous θ) (hθm : StrictMono θ)
    (hθp : ∀ q, θ (q + 1) = θ q + 2 * Real.pi) (hγp : Function.Periodic γ 1)
    (hd : ∀ q, HasDerivAt γ (e (θ q)) q) (a q : ℝ) (h1 : a < q) (h2 : q < a + 1) :
    0 < cross (e (θ a)) (γ q - γ a) := by
  set f : ℝ → ℝ := fun q => cross (e (θ a)) (γ q - γ a) with hf
  have hfd : ∀ q, HasDerivAt f (Real.sin (θ q - θ a)) q := by
    intro q
    have := cross_hasDeriv (hasDerivAt_const q (e (θ a))) ((hd q).sub_const (γ a))
    rw [cross_e_e] at this
    convert this using 1
    simp [cross]
  have hfc : Continuous f := continuous_iff_continuousAt.2 fun q => (hfd q).continuousAt
  have f0 : f a = 0 := by simp [hf, cross]
  have f1 : f (a + 1) = 0 := by simp [hf, hγp a, cross]
  obtain ⟨b, hb, hbe⟩ : θ a + Real.pi ∈ θ '' Icc a (a + 1) := by
    apply intermediate_value_Icc (by linarith) hθc.continuousOn
    rw [hθp]; constructor <;> linarith [Real.pi_pos]
  have inc : StrictMonoOn f (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) hfc.continuousOn
    intro x hx
    rw [interior_Icc] at hx
    rw [(hfd x).deriv]
    apply Real.sin_pos_of_pos_of_lt_pi
    · linarith [hθm hx.1]
    · linarith [hθm hx.2]
  have dec : StrictAntiOn f (Icc b (a + 1)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hfc.continuousOn
    intro x hx
    rw [interior_Icc] at hx
    rw [(hfd x).deriv]
    have := Real.sin_pos_of_pos_of_lt_pi (x := θ x - θ a - Real.pi) (by linarith [hθm hx.1])
      (by have := hθm hx.2; rw [hθp] at this; linarith)
    rw [Real.sin_sub_pi] at this
    linarith
  change 0 < f q
  rcases le_total q b with h | h
  · rw [← f0]; exact inc (left_mem_Icc.2 hb.1) ⟨h1.le, h⟩ h1
  · rw [← f1]; exact dec ⟨h, h2.le⟩ (right_mem_Icc.2 hb.2) h2

set_option maxHeartbeats 2000000 in
lemma table_of_angle {γ : ℝ → ℂ} {θ : ℝ → ℝ} (hγs : ContDiff ℝ ∞ γ) (hθs : ContDiff ℝ ∞ θ)
    (hθd : ∀ q, 0 < deriv θ q)
    (hθp : ∀ q, θ (q + 1) = θ q + 2 * Real.pi) (hγp : Function.Periodic γ 1)
    (hd : ∀ q, HasDerivAt γ (e (θ q)) q) : IsBilliardTable γ := by
  have hθm : StrictMono θ := strictMono_of_deriv_pos hθd
  have hθD : ∀ q, HasDerivAt θ (deriv θ q) q := fun q =>
    (hθs.differentiable (by simp) q).hasDerivAt
  have hed : ∀ q, HasDerivAt (fun q => e (θ q)) (((deriv θ q : ℝ) : ℂ) * (Complex.I * e (θ q))) q := by
    intro q
    have := (e_hasDeriv (θ q)).scomp q (hθD q)
    simp only [Complex.real_smul] at this
    exact this
  have hpos := cross_pos_of_angle hθs.continuous hθm hθp hγp hd
  have hred : ∀ a q : ℝ, ∃ r, a ≤ r ∧ r < a + 1 ∧ γ r = γ q := by
    intro a q
    obtain ⟨y, hy, hy'⟩ := hγp.exists_mem_Ico one_pos q a
    exact ⟨y, hy.1, hy.2, hy'.symm⟩
  have hnn : ∀ a q, 0 ≤ cross (e (θ a)) (γ q - γ a) := by
    intro a q
    obtain ⟨r, h1, h2, h3⟩ := hred a q
    rw [← h3]
    rcases h1.eq_or_lt with rfl | h
    · simp [cross]
    · exact (hpos a r h h2).le
  have hinj : InjOn γ (Ico 0 1) := by
    have key : ∀ x ∈ Ico (0:ℝ) 1, ∀ y ∈ Ico (0:ℝ) 1, x < y → γ x ≠ γ y := by
      intro x hx y hy hxy he
      have := hpos x y hxy (by linarith [hx.1, hy.2])
      rw [he] at this
      simp [cross] at this
    intro x hx y hy he
    rcases lt_trichotomy x y with h | h | h
    · exact absurd he (key x hx y hy h)
    · exact h
    · exact absurd he.symm (key y hy x hx h)
  set g : ℂ → ℝ → ℝ := fun x a => cross (e (θ a)) (x - γ a) with hg
  have hgc : Continuous (fun p : ℂ × ℝ => g p.1 p.2) := by
    have h1 : Continuous fun p : ℂ × ℝ => (e (θ p.2), p.1 - γ p.2) :=
      (e_cont.comp (hθs.continuous.comp continuous_snd)).prodMk
        (continuous_fst.sub (hγs.continuous.comp continuous_snd))
    exact cross_cont.comp h1
  have hgc1 : ∀ x, Continuous (g x) := fun x => hgc.comp (by fun_prop : Continuous fun a => (x, a))
  have hgp : ∀ x a, g x (a + 1) = g x a := by
    intro x a; simp only [hg, hθp, e_two_pi, hγp a]
  have hmin : ∀ x, ∃ a, ∀ b, g x a ≤ g x b := by
    intro x
    obtain ⟨a, -, ha⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (zero_le_one' ℝ))
      (hgc1 x).continuousOn
    refine ⟨a, fun b => ?_⟩
    obtain ⟨y, hy, hy'⟩ := (show Function.Periodic (g x) 1 from hgp x).exists_mem_Ico one_pos b 0
    rw [hy']
    exact ha ⟨hy.1, by linarith [hy.2]⟩
  have hglip : ∀ x y a, g x a - ‖x - y‖ ≤ g y a := by
    intro x y a
    have h := abs_cross_le (e (θ a)) (x - y)
    rw [norm_e, one_mul] at h
    have h2 := (abs_le.1 h).2
    have h3 : cross (e (θ a)) (x - y) = g x a - g y a := by simp [hg, cross]; ring
    linarith
  set K : Set ℂ := {x | ∀ a, 0 ≤ g x a} with hK
  have hKclosed : IsClosed K := by
    rw [hK, ofPred_forall]
    exact isClosed_iInter fun a => isClosed_le continuous_const
      (hgc.comp (by fun_prop : Continuous fun x : ℂ => (x, a)))
  have hKconv : Convex ℝ K := by
    intro x hx y hy s t hs ht hst a
    have h1 := hx a
    have h2 := hy a
    have h3 : g (s • x + t • y) a = s * g x a + t * g y a := by
      have : s = 1 - t := by linarith
      subst this
      simp [hg, cross]; ring
    rw [h3]; positivity
  have hrange : ∀ q, γ q ∈ K := fun q a => hnn a q
  have hint : ∀ x, (∀ a, 0 < g x a) → x ∈ interior K := by
    intro x hx
    obtain ⟨a, ha⟩ := hmin x
    rw [mem_interior_iff_mem_nhds]
    apply mem_of_superset (Metric.ball_mem_nhds x (hx a))
    intro y hy b
    have := hglip x y b
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hy
    linarith [ha b]
  have hbdd : Bornology.IsBounded K := by
    obtain ⟨M, hM⟩ : ∃ M, ∀ a, ‖γ a‖ ≤ M := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
        (s := Icc (0:ℝ) 1) hγs.continuous.continuousOn
      refine ⟨M, fun a => ?_⟩
      obtain ⟨r, h1, h2, h3⟩ := hred 0 a
      rw [← h3]; exact hM r ⟨h1, by linarith⟩
    rw [isBounded_iff_forall_norm_le]
    refine ⟨M, fun x hx => ?_⟩
    -- an angle with `cross (e φ) x = -‖x‖`
    obtain ⟨a, ha⟩ : ∃ a, e (θ a) = e (x.arg + Real.pi / 2) := by
      obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico Real.two_pi_pos (x.arg + Real.pi / 2) (θ 0)
      obtain ⟨a, -, ha⟩ : (x.arg + Real.pi / 2) + n • (2 * Real.pi) ∈ θ '' Icc 0 1 := by
        apply intermediate_value_Icc zero_le_one hθs.continuous.continuousOn
        have := hθp 0
        rw [zero_add] at this
        rw [this]; exact ⟨hn.1, hn.2.le⟩
      refine ⟨a, ?_⟩
      rw [ha]
      apply Complex.ext
      · rw [e_re, e_re]; simp only [zsmul_eq_mul]; exact Real.cos_add_int_mul_two_pi _ n
      · rw [e_im, e_im]; simp only [zsmul_eq_mul]; exact Real.sin_add_int_mul_two_pi _ n
    have h1 := hx a
    have hxe : x = (‖x‖ : ℂ) * e x.arg := by
      simp only [e]; exact (Complex.norm_mul_exp_arg_mul_I x).symm
    have h2 : cross (e (θ a)) x = -‖x‖ := by
      rw [ha]
      have : cross (e (x.arg + Real.pi / 2)) ((‖x‖ : ℂ) * e x.arg)
          = ‖x‖ * cross (e (x.arg + Real.pi / 2)) (e x.arg) := by simp [cross]; ring
      rw [congrArg (cross (e (x.arg + Real.pi / 2))) hxe, this, cross_e_e]
      simp
    have h3 := abs_cross_le (e (θ a)) (γ a)
    rw [norm_e, one_mul] at h3
    have h4 := (abs_le.1 h3).1
    simp only [hg, cross_sub_right, h2] at h1
    linarith [hM a]
  have hne : (interior K).Nonempty := by
    refine ⟨(2:ℝ)⁻¹ • γ 0 + (2:ℝ)⁻¹ • γ (1/2), hint _ fun a => ?_⟩
    have h3 : g ((2:ℝ)⁻¹ • γ 0 + (2:ℝ)⁻¹ • γ (1/2)) a = 2⁻¹ * g (γ 0) a + 2⁻¹ * g (γ (1/2)) a := by
      simp [hg, cross]; ring
    rw [h3]
    have p1 : 0 ≤ g (γ 0) a := hnn a 0
    have p2 : 0 ≤ g (γ (1/2)) a := hnn a (1/2)
    by_contra hcon
    have z1 : g (γ 0) a = 0 := by linarith
    have z2 : g (γ (1/2)) a = 0 := by linarith
    have hz : ∀ q, g (γ q) a = 0 → γ q = γ a := by
      intro q hq
      obtain ⟨r, h1, h2, h3⟩ := hred a q
      rcases h1.eq_or_lt with rfl | h
      · exact h3.symm
      · have := hpos a r h h2
        rw [h3] at this
        simp only [hg] at hq
        linarith
    have := hinj (by simp : (0:ℝ) ∈ Ico (0:ℝ) 1) (by norm_num : (1/2:ℝ) ∈ Ico (0:ℝ) 1)
      ((hz 0 z1).trans (hz _ z2).symm)
    norm_num at this
  have hfr : frontier K = range γ := by
    rw [hKclosed.frontier_eq]
    ext x
    constructor
    · rintro ⟨hxK, hxi⟩
      obtain ⟨a, ha⟩ := hmin x
      have h0 : g x a = 0 := by
        by_contra hcon
        exact hxi (hint x fun b => lt_of_lt_of_le (lt_of_le_of_ne (hxK a) (Ne.symm hcon)) (ha b))
      have hD : HasDerivAt (g x) (cross (((deriv θ a : ℝ) : ℂ) * (Complex.I * e (θ a))) (x - γ a)
          + cross (e (θ a)) (0 - e (θ a))) a :=
        cross_hasDeriv (hed a) ((hasDerivAt_const a x).sub (hd a))
      have hz := (show IsLocalMin (g x) a from Eventually.of_forall ha).hasDerivAt_eq_zero hD
      have hθa := hθd a
      have h5 : (e (θ a)).re * (x - γ a).re + (e (θ a)).im * (x - γ a).im = 0 := by
        have : cross (((deriv θ a : ℝ) : ℂ) * (Complex.I * e (θ a))) (x - γ a)
          + cross (e (θ a)) (0 - e (θ a)) =
          -(deriv θ a) * ((e (θ a)).re * (x - γ a).re + (e (θ a)).im * (x - γ a).im) := by
          simp [cross]; ring
        rw [this] at hz
        rcases mul_eq_zero.1 hz with h | h
        · linarith
        · exact h
      have h6 : (e (θ a)).re * (x - γ a).im - (e (θ a)).im * (x - γ a).re = 0 := h0
      have h7 : (e (θ a)).re ^ 2 + (e (θ a)).im ^ 2 = 1 := by
        rw [e_re, e_im]; exact Real.cos_sq_add_sin_sq _
      refine ⟨a, ?_⟩
      have h8 : x - γ a = 0 := by
        apply Complex.ext
        · simp only [Complex.zero_re]
          linear_combination (e (θ a)).re * h5 - (e (θ a)).im * h6 - (x - γ a).re * h7
        · simp only [Complex.zero_im]
          linear_combination (e (θ a)).im * h5 + (e (θ a)).re * h6 - (x - γ a).im * h7
      exact (sub_eq_zero.1 h8).symm
    · rintro ⟨q, rfl⟩
      refine ⟨hrange q, fun hi => ?_⟩
      rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hi
      obtain ⟨r, hr, hb⟩ := hi
      have hm : γ q - ((r/2 : ℝ) : ℂ) * (Complex.I * e (θ q)) ∈ K := by
        apply hb
        rw [Metric.mem_ball, dist_eq_norm]
        simp only [sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_I, norm_e,
          Complex.norm_real, Real.norm_eq_abs]
        rw [abs_of_pos (by positivity)]; linarith
      have h1 := hm q
      have h2 : g (γ q - ((r/2 : ℝ) : ℂ) * (Complex.I * e (θ q))) q
          = -(r/2) * ((e (θ q)).re ^ 2 + (e (θ q)).im ^ 2) := by
        simp [hg, cross]; ring
      rw [h2, e_re, e_im, Real.cos_sq_add_sin_sq] at h1
      linarith
  have hder : deriv γ = fun q => e (θ q) := funext fun q => (hd q).deriv
  refine ⟨⟨hγs.continuous, hγp, hinj, unitSpeed_of_deriv hd fun q => norm_e _,
    K, hKconv, Metric.isCompact_of_isClosed_isBounded hKclosed hbdd, hne, hfr, ?_⟩, hγs, ?_⟩
  · intro q v hv x hx
    rw [hv.unique (hd q)]
    exact hx q
  · intro q
    rw [hder, (hed q).deriv]
    have : cross (e (θ q)) (((deriv θ q : ℝ) : ℂ) * (Complex.I * e (θ q)))
        = deriv θ q * ((e (θ q)).re ^ 2 + (e (θ q)).im ^ 2) := by simp [cross]; ring
    rw [this, e_re, e_im, Real.cos_sq_add_sin_sq, mul_one]
    exact hθd q
