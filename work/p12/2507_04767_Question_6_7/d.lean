
/-! ### Convergence to the given curve -/

lemma avS_window {E : ℝ → ℝ} (h : Ker E) {Θ : ℝ → ℝ} (hΘ : Monotone Θ)
    (hΘp : ∀ q, Θ (q + 1) = Θ q + 2 * Real.pi) (φ a : ℝ) :
    avS Θ E φ = a + ∫ q in a..(a + 1), E (φ - Θ q) * 1 := by
  have hii : ∀ x y, IntervalIntegrable (fun q => E (φ - Θ q) * 1) volume x y := fun x y =>
    avg_ii hΘ (w := fun _ => (1:ℝ)) measurable_const (by simp) h.Es.continuous φ x y
  have hper : Function.Periodic (fun q => E (φ - Θ q) * 1 + q) 1 := by
    intro q
    have h1 := h.Ep (φ - Θ (q + 1))
    rw [show φ - Θ (q + 1) + 2 * Real.pi = φ - Θ q by rw [hΘp]; ring] at h1
    simp only [h1]; ring
  have h2 := hper.intervalIntegral_add_eq a 0
  have hid : ∀ x y, IntervalIntegrable (fun q : ℝ => q) volume x y := fun x y =>
    continuous_id.intervalIntegrable x y
  rw [intervalIntegral.integral_add (hii _ _) (hid _ _),
    intervalIntegral.integral_add (hii _ _) (hid _ _),
    integral_id, integral_id, zero_add] at h2
  unfold avS
  linarith

lemma Ker.mono {E} (h : Ker E) : Monotone E := (strictMono_of_deriv_pos h.Ed).monotone

lemma inv_tendsto {E : ℕ → ℝ → ℝ} (h : ∀ n, Ker (E n))
    (hlim : ∀ x, 0 < x → x < 2 * Real.pi → Tendsto (fun n => E n x) atTop (𝓝 1))
    {Θ : ℝ → ℝ} (hΘ : Monotone Θ) (hΘp : ∀ q, Θ (q + 1) = Θ q + 2 * Real.pi)
    (hcl : ∫ q in (0:ℝ)..1, e (Θ q) = 0) {q : ℝ} (hq : ContinuousAt Θ q) :
    Tendsto (fun n => Function.invFun (avS Θ (E n)) q) atTop (𝓝 (Θ q)) := by
  have hpi := Real.pi_pos
  have hdat := fun n => (h n).datum hΘ hcl
  have hsm := fun n => strictMono_of_deriv_pos (hdat n).Sd
  have hii : ∀ n φ x y, IntervalIntegrable (fun q => E n (φ - Θ q) * 1) volume x y :=
    fun n φ x y =>
    avg_ii hΘ (w := fun _ => (1:ℝ)) measurable_const (by simp) (h n).Es.continuous φ x y
  rw [tendsto_order]
  constructor
  · intro b hb
    set φ := max b (Θ q - Real.pi) with hφ
    have hφq : φ < Θ q := max_lt hb (by linarith)
    have hev : ∀ᶠ r in 𝓝 q, φ < Θ r := hq.eventually (lt_mem_nhds hφq)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    set a := q - δ / 2
    have ha : φ < Θ a := hball (by
      rw [Real.dist_eq, show a - q = -(δ/2) by simp only [a]; ring, abs_neg,
        abs_of_pos (by positivity)]; linarith)
    have haq : a < q := by simp only [a]; linarith
    set η := Θ a - φ with hη
    have hη0 : 0 < η := by simp only [hη]; linarith
    have hη1 : η < 2 * Real.pi := by
      have h1 := hΘ haq.le
      have h2 : Θ q - Real.pi ≤ φ := le_max_right _ _
      simp only [hη]; linarith
    have hE : Tendsto (fun n => a + E n (-η)) atTop (𝓝 a) := by
      have h1 := (hlim (2 * Real.pi - η) (by linarith) (by linarith)).sub_const 1
      have h2 : ∀ n, E n (2 * Real.pi - η) - 1 = E n (-η) := by
        intro n
        have := (h n).Ep (-η)
        rw [show -η + 2 * Real.pi = 2 * Real.pi - η by ring] at this
        linarith
      simp only [h2, sub_self] at h1
      simpa using h1.const_add a
    filter_upwards [hE.eventually (gt_mem_nhds haq)] with n hn
    refine lt_of_le_of_lt (le_max_left b (Θ q - Real.pi)) ?_
    rw [← (hsm n).lt_iff_lt, (hdat n).right]
    refine lt_of_le_of_lt ?_ hn
    rw [avS_window (h n) hΘ hΘp _ a]
    gcongr
    have h3 : ∫ r in a..(a + 1), E n (φ - Θ r) * 1 ≤ ∫ r in a..(a + 1), E n (-η) := by
      apply intervalIntegral.integral_mono_on (by linarith) (hii _ _ _ _) intervalIntegrable_const
      intro r hr
      rw [mul_one]
      apply (h n).mono
      have := hΘ hr.1
      simp only [hη]; linarith
    refine h3.trans ?_
    simp
  · intro b hb
    set φ := min b (Θ q + Real.pi) with hφ
    have hφq : Θ q < φ := lt_min hb (by linarith)
    have hev : ∀ᶠ r in 𝓝 q, Θ r < φ := hq.eventually (gt_mem_nhds hφq)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
    set a := q + δ / 2
    have ha : Θ a < φ := hball (by
      rw [Real.dist_eq, show a - q = (δ/2) by simp only [a]; ring,
        abs_of_pos (by positivity)]; linarith)
    have haq : q < a := by simp only [a]; linarith
    set η := φ - Θ a with hη
    have hη0 : 0 < η := by simp only [hη]; linarith
    have hη1 : η < 2 * Real.pi := by
      have h1 := hΘ haq.le
      have h2 : φ ≤ Θ q + Real.pi := min_le_right _ _
      simp only [hη]; linarith
    have hE : Tendsto (fun n => a - 1 + E n η) atTop (𝓝 a) := by
      simpa using (hlim η hη0 hη1).const_add (a - 1)
    filter_upwards [hE.eventually (lt_mem_nhds haq)] with n hn
    refine lt_of_lt_of_le ?_ (min_le_left b (Θ q + Real.pi))
    rw [← (hsm n).lt_iff_lt, (hdat n).right]
    refine lt_of_lt_of_le hn ?_
    rw [avS_window (h n) hΘ hΘp _ (a - 1)]
    gcongr
    have h3 : ∫ r in (a - 1)..(a - 1 + 1), E n η ≤ ∫ r in (a - 1)..(a - 1 + 1),
        E n (φ - Θ r) * 1 := by
      apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const (hii _ _ _ _)
      intro r hr
      rw [mul_one]
      apply (h n).mono
      have := hΘ (show r ≤ a by linarith [hr.2])
      simp only [hη]; linarith
    refine le_trans ?_ h3
    simp

lemma main_of_angle {C : ℝ → ℂ} (hCp : Function.Periodic C 1) {Θ : ℝ → ℝ} (hΘ : Monotone Θ)
    (hΘp : ∀ q, Θ (q + 1) = Θ q + 2 * Real.pi)
    (hC : ∀ q, C q - C 0 = ∫ r in (0:ℝ)..q, e (Θ r)) :
    ∃ α : ℕ → ℝ → ℂ, (∀ i, IsBilliardTable (α i)) ∧
      (∀ ε : ℝ≥0∞, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, dB (α m) (α n) < ε) ∧
      TendstoUniformly α C atTop := by
  have hpi := Real.pi_pos
  have hcl : ∫ q in (0:ℝ)..1, e (Θ q) = 0 := by
    rw [← hC 1]
    have := hCp 0
    rw [zero_add] at this
    rw [this, sub_self]
  set r : ℕ → ℝ := fun n => 1 - 1 / ((n:ℝ) + 1) with hr
  have r0 : ∀ n, 0 ≤ r n := by
    intro n
    have : 1 / ((n:ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).2 (by simp)
    simp only [hr]; linarith
  have r1 : ∀ n, r n < 1 := by
    intro n
    have : 0 < 1 / ((n:ℝ) + 1) := by positivity
    simp only [hr]; linarith
  have rl : Tendsto r atTop (𝓝 1) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
    rwa [sub_zero] at this
  have hk : ∀ n, Ker (pk (r n)) := fun n => pk_ker (r0 n) (r1 n)
  have hdat := fun n => (hk n).datum hΘ hcl
  set α : ℕ → ℝ → ℂ := fun n => table (avS Θ (pk (r n))) (avP Θ (pk (r n))) (C 0) with hα
  refine ⟨α, fun n => (hdat n).isTable _, ?_, ?_⟩
  · intro ε hε
    have hL := pk_L1 r0 r1 rl
    obtain ⟨δ, hδ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ < ε := by
      obtain ⟨δ, h1, h2⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
      exact ⟨δ, ENNReal.ofReal_pos.1 h2.1, h2.2⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hL.eventually (gt_mem_nhds (half_pos hδ0)))
    refine ⟨N, fun m hm n hn => ?_⟩
    refine lt_of_le_of_lt ((dB_ker_le (hk m) (hk n) hΘ hcl (C 0)).trans ?_) hδ
    apply ENNReal.ofReal_le_ofReal
    have im : IntervalIntegrable (fun x => |pk (r m) x - 1|) volume 0 (2 * Real.pi) :=
      (((hk m).Es.continuous.sub continuous_const).abs).intervalIntegrable _ _
    have i_n : IntervalIntegrable (fun x => |pk (r n) x - 1|) volume 0 (2 * Real.pi) :=
      (((hk n).Es.continuous.sub continuous_const).abs).intervalIntegrable _ _
    calc _ ≤ ∫ x in (0:ℝ)..(2 * Real.pi), (|pk (r n) x - 1| + |pk (r m) x - 1|) := by
          apply intervalIntegral.integral_mono_on (by positivity)
            ((((hk n).Es.continuous.sub (hk m).Es.continuous).abs).intervalIntegrable _ _)
            (i_n.add im)
          intro x _
          have := abs_sub_le (pk (r n) x) 1 (pk (r m) x)
          rwa [abs_sub_comm 1 (pk (r m) x)] at this
      _ = _ := intervalIntegral.integral_add i_n im
      _ ≤ δ := by linarith [hN m hm, hN n hn]
  · set θ : ℕ → ℝ → ℝ := fun n => Function.invFun (avS Θ (pk (r n))) with hθ
    have hθc : ∀ n, Continuous fun q => e (θ n q) := fun n =>
      e_cont.comp (hdat n).inv_smooth.continuous
    have hαi : ∀ n q, α n q - C 0 = ∫ s in (0:ℝ)..q, e (θ n s) := by
      intro n q
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => (hdat n).table_deriv (C 0) t) ((hθc n).intervalIntegrable _ _)]
      simp [hα, table]
    have hei : ∀ a b, IntervalIntegrable (fun q => e (Θ q)) volume a b := by
      intro a b
      have := avg_ii hΘ (e_meas hΘ) (fun q => (norm_e _).le)
        (F := fun _ => (1:ℂ)) continuous_const 0 a b
      simpa using this
    have hlim : Tendsto (fun n => ∫ q in (0:ℝ)..1, ‖e (θ n q) - e (Θ q)‖) atTop (𝓝 0) := by
      have : Tendsto (fun n => ∫ q in (0:ℝ)..1, ‖e (θ n q) - e (Θ q)‖) atTop
          (𝓝 (∫ q in (0:ℝ)..1, (0:ℝ))) := by
        apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (2:ℝ))
        · exact Eventually.of_forall fun n =>
            (((hθc n).measurable.sub (e_meas hΘ)).norm).aestronglyMeasurable
        · refine Eventually.of_forall fun n => Eventually.of_forall fun x _ => ?_
          rw [norm_norm]
          refine (norm_sub_le _ _).trans ?_
          rw [norm_e, norm_e]; norm_num
        · exact intervalIntegrable_const
        · have hae : ∀ᵐ q : ℝ, ContinuousAt Θ q := by
            rw [ae_iff]
            exact hΘ.countable_not_continuousAt.measure_zero _
          filter_upwards [hae] with q hq _
          have h1 := inv_tendsto hk (fun x h0 h1 => pk_tendsto rl h0 h1) hΘ hΘp hcl hq
          have h2 := ((e_cont.tendsto _).comp h1).sub_const (e (Θ q))
          simpa using h2.norm
      simpa using this
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with n hn q
    have hper : Function.Periodic (fun q => C q - α n q) 1 := by
      intro q
      simp only [hCp q, ((hdat n).isTable (C 0)).convexCurve.periodic q, hα]
    obtain ⟨s, hs, hs'⟩ := hper.exists_mem_Ico one_pos q 0
    rw [zero_add] at hs
    change C q - α n q = C s - α n s at hs'
    rw [dist_eq_norm, hs', norm_sub_rev]
    refine lt_of_le_of_lt ?_ hn
    have h1 : α n s - C s = ∫ t in (0:ℝ)..s, (e (θ n t) - e (Θ t)) := by
      rw [intervalIntegral.integral_sub ((hθc n).intervalIntegrable _ _) (hei _ _), ← hαi, ← hC]
      ring
    rw [h1]
    refine (intervalIntegral.norm_integral_le_integral_norm hs.1).trans ?_
    exact intervalIntegral.integral_mono_interval le_rfl hs.1 hs.2.le
      (Eventually.of_forall fun t => norm_nonneg _)
      (((hθc n).intervalIntegrable _ _).sub (hei _ _)).norm
