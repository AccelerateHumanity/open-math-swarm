
lemma measurable_wt {ψ : X → ℂ} {G : X → X →L[ℝ] ℂ} (hψ : Measurable ψ) (hG : Measurable G)
    (u : ℝ) : Measurable (wt ψ G u) := by
  unfold wt; fun_prop

lemma near_one {p : ℝ} (hp : 1 ≤ p) {ψ : X → ℂ} {G : X → X →L[ℝ] ℂ} (hψ : Measurable ψ)
    (hG : Measurable G) (hR : Rem μ ψ G) {u : ℝ} (hu : 0 < u) :
    ∫⁻ h in ball 0 u, modN μ p (PG ψ G) h ∂μ ≤ (2 ^ p * 2 ^ p * 2 ^ p) *
      (osc μ p G u + μ (ball 0 u) * ∫⁻ x, (‖G x‖ₑ * wt ψ G u x) ^ p ∂μ) := by
  have hp0 : 0 ≤ p := by linarith
  have h2p : (1 : ℝ≥0∞) ≤ 2 ^ p := ENNReal.one_le_rpow (by norm_num) (by linarith)
  have hwm := measurable_wt hψ hG u
  have m1 : Measurable fun z : X × X => ‖G (z.2 + z.1) - G z.2‖ₑ ^ p := by fun_prop
  have m2 : Measurable fun z : X × X => ‖ψ (z.2 + z.1) - ψ z.2 - G z.2 z.1‖ₑ ^ p := by
    have : Measurable fun z : X × X => G z.2 z.1 :=
      ContinuousLinearMap.measurable_apply₂.comp ((hG.comp measurable_snd).prodMk measurable_fst)
    exact ((((hψ.comp (by fun_prop)).sub (hψ.comp measurable_snd)).sub this).enorm).pow_const _
  have b1 := measurable_modN (p := p) μ hG
  have b2 : Measurable fun h => ∫⁻ x, ‖ψ (x + h) - ψ x - G x h‖ₑ ^ p ∂μ := m2.lintegral_prod_right'
  set c : ℝ≥0∞ := ENNReal.ofReal (2 / u) with hc
  set W := ∫⁻ x, (‖G x‖ₑ * wt ψ G u x) ^ p ∂μ with hW
  calc _ ≤ ∫⁻ h in ball 0 u, (2 ^ p * modN μ p G h +
        2 ^ p * 2 ^ p * c ^ p * ∫⁻ x, ‖ψ (x + h) - ψ x - G x h‖ₑ ^ p ∂μ +
        2 ^ p * 2 ^ p * 2 ^ p * W) ∂μ := by
        refine setLIntegral_mono' measurableSet_ball fun h hh => ?_
        have a1 : Measurable fun x => ‖G (x + h) - G x‖ₑ ^ p :=
          m1.comp (f := fun x => (h, x)) (by fun_prop)
        have a2 : Measurable fun x => ‖ψ (x + h) - ψ x - G x h‖ₑ ^ p :=
          m2.comp (f := fun x => (h, x)) (by fun_prop)
        have a3 : Measurable fun x => (‖G x‖ₑ * wt ψ G u x) ^ p := by fun_prop
        calc modN μ p (PG ψ G) h ≤ ∫⁻ x, (2 ^ p * ‖G (x + h) - G x‖ₑ ^ p +
              2 ^ p * 2 ^ p * c ^ p * ‖ψ (x + h) - ψ x - G x h‖ₑ ^ p +
              2 ^ p * 2 ^ p * 2 ^ p * (‖G x‖ₑ * wt ψ G u x) ^ p) ∂μ := by
              refine lintegral_mono fun x => ?_
              calc _ ≤ (‖G (x + h) - G x‖ₑ +
                  (c * ‖ψ (x + h) - ψ x - G x h‖ₑ + 2 * (‖G x‖ₑ * wt ψ G u x))) ^ p := by
                    gcongr
                    exact PG_diff ψ G hu x h (mem_ball_zero_iff.1 hh)
                _ ≤ 2 ^ p * (‖G (x + h) - G x‖ₑ ^ p +
                  2 ^ p * ((c * ‖ψ (x + h) - ψ x - G x h‖ₑ) ^ p +
                    (2 * (‖G x‖ₑ * wt ψ G u x)) ^ p)) := by
                    refine (add_rpow_le hp _ _).trans ?_
                    gcongr
                    exact add_rpow_le hp _ _
                _ = _ := by
                    rw [ENNReal.mul_rpow_of_nonneg c _ hp0, ENNReal.mul_rpow_of_nonneg 2 _ hp0]
                    ring
          _ = _ := by
              rw [lintegral_add_right _ (a3.const_mul _), lintegral_add_right _ (a2.const_mul _),
                lintegral_const_mul _ a1, lintegral_const_mul _ a2, lintegral_const_mul _ a3]
              rfl
    _ = 2 ^ p * (∫⁻ h in ball 0 u, modN μ p G h ∂μ) + 2 ^ p * 2 ^ p * c ^ p *
          (∫⁻ h in ball 0 u, ∫⁻ x, ‖ψ (x + h) - ψ x - G x h‖ₑ ^ p ∂μ ∂μ) +
          2 ^ p * 2 ^ p * 2 ^ p * W * μ (ball 0 u) := by
        rw [lintegral_add_right _ measurable_const, lintegral_add_right _ (b2.const_mul _),
          lintegral_const_mul _ b1, lintegral_const_mul _ b2, setLIntegral_const]
    _ ≤ 2 ^ p * (∫⁻ h in ball 0 u, modN μ p G h ∂μ) + 2 ^ p * 2 ^ p * 2 ^ p *
          (∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ h in ball 0 u, modN μ p G (s • h) ∂μ) +
          2 ^ p * 2 ^ p * 2 ^ p * W * μ (ball 0 u) := by
        refine add_le_add (add_le_add le_rfl ?_) le_rfl
        rw [mul_assoc (2 ^ p * 2 ^ p) (c ^ p), mul_assoc (2 ^ p * 2 ^ p) (2 ^ p)]
        refine mul_le_mul_right ?_ _
        refine (mul_le_mul_right (rem_le μ hp hG hR u) _).trans ?_
        rw [← mul_assoc, ← ENNReal.mul_rpow_of_nonneg _ _ hp0, hc,
          ← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hu.ne']
        simp
    _ ≤ (2 ^ p * 2 ^ p * 2 ^ p) * (∫⁻ h in ball 0 u, modN μ p G h ∂μ) + 2 ^ p * 2 ^ p * 2 ^ p *
          (∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ h in ball 0 u, modN μ p G (s • h) ∂μ) +
          2 ^ p * 2 ^ p * 2 ^ p * W * μ (ball 0 u) := by
        gcongr
        exact le_mul_of_one_le_left zero_le (one_le_mul h2p h2p)
    _ = _ := by rw [osc]; ring

lemma near [Nontrivial X] (p a : ℝ) (hp : 1 ≤ p) (ha0 : 0 < a) (ha : a < 1) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ (ψ : X → ℂ) (G : X → X →L[ℝ] ℂ), Measurable ψ →
      Measurable G → Rem μ ψ G → ∀ K κ : ℕ, K ≤ κ →
      energy μ p (Module.finrank ℝ X + a) (rr κ) (PG ψ G) ≤
        C * (energy μ p (Module.finrank ℝ X + a) (rr κ) G + TT μ p a ψ G K +
          ((2 : ℝ≥0∞) ^ p) ^ K * ((2 : ℝ≥0∞) ^ (a - p)) ^ κ * ∫⁻ x, ‖G x‖ₑ ^ p ∂μ) := by
  have hp0 : 0 ≤ p := by linarith
  obtain ⟨C, hC, hsc⟩ := scales hp ha
  set n := Module.finrank ℝ X with hn
  set b : ℝ := n + a with hbdef
  have hb0 : 0 < b := by positivity
  have hb : (Module.finrank ℝ X : ℝ) ≤ b := by linarith
  set β := μ (ball (0 : X) 1) with hβ
  have hβt : β ≠ ∞ := measure_ball_lt_top.ne
  set A : ℝ≥0∞ := 2 ^ a with hA
  set c8 : ℝ≥0∞ := 2 ^ p * 2 ^ p * 2 ^ p with hc8
  have h2pt := two_rpow_ne_top p
  have hc8t : c8 ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top h2pt h2pt) h2pt
  set g := 2 * geo ((2 : ℝ≥0∞) ^ b) with hg
  have hgt : g ≠ ∞ := ENNReal.mul_ne_top (by simp) (geo_ne_top (one_lt_two_rpow hb0))
  have hB : (2 : ℝ≥0∞) ^ b = 2 ^ n * A := by
    rw [hbdef, ENNReal.rpow_add _ _ (by norm_num) (by norm_num), ENNReal.rpow_natCast]
  have hd : (2 : ℝ≥0∞) ^ n * 2⁻¹ ^ n = 1 := by
    rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
  refine ⟨2 ^ b * c8 * (g + β * C), ?_, ?_⟩
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (two_rpow_ne_top b) hc8t)
      (ENNReal.add_ne_top.2 ⟨hgt, ENNReal.mul_ne_top hβt hC⟩)
  intro ψ G hψ hG hR K κ hK
  set Gp := ∫⁻ x, ‖G x‖ₑ ^ p ∂μ with hGp
  set Q : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ p) ^ K * ((2 : ℝ≥0∞) ^ (a - p)) ^ κ with hQ
  let W : ℕ → ℝ≥0∞ := fun k => ∫⁻ x, (‖G x‖ₑ * wt ψ G (rr k) x) ^ p ∂μ
  have hWm : ∀ k, Measurable fun x => (‖G x‖ₑ * wt ψ G (rr k) x) ^ p := fun k => by
    have := measurable_wt hψ hG (rr k)
    fun_prop
  have hEm : ∀ v : ℝ, MeasurableSet {x | ‖ψ x‖ ≤ v * ‖G x‖} := fun v =>
    measurableSet_le (by fun_prop) (by fun_prop)
  have hgm : ∀ v : ℝ, Measurable ({x | ‖ψ x‖ ≤ v * ‖G x‖}.indicator (fun x => ‖G x‖ₑ ^ p)) :=
    fun v => Measurable.indicator (by fun_prop) (hEm v)
  -- the weighted sum of the `W`
  have hWsum : ∑' j : ℕ, A ^ (κ + j) * W (κ + j) ≤ C * (TT μ p a ψ G K + Q * Gp) := by
    calc ∑' j : ℕ, A ^ (κ + j) * W (κ + j) =
          ∫⁻ x, ∑' j : ℕ, A ^ (κ + j) * (‖G x‖ₑ * wt ψ G (rr (κ + j)) x) ^ p ∂μ := by
          rw [lintegral_tsum fun j => ((hWm _).const_mul _).aemeasurable]
          congr 1; ext j
          rw [lintegral_const_mul _ (hWm _)]
      _ ≤ ∫⁻ x, C * (∑' j : ℕ, A ^ (K + j) *
            {x | ‖ψ x‖ ≤ rr (K + j) * ‖G x‖}.indicator (fun x => ‖G x‖ₑ ^ p) x +
            Q * ‖G x‖ₑ ^ p) ∂μ := by
          refine lintegral_mono fun x => ?_
          set ρ := ‖G x‖ₑ / ‖ψ x‖ₑ with hρ
          have e1 : ∑' j : ℕ, A ^ (κ + j) * (‖G x‖ₑ * wt ψ G (rr (κ + j)) x) ^ p =
              ‖G x‖ₑ ^ p * ∑' j : ℕ, A ^ (κ + j) * min 1 (2⁻¹ ^ (κ + j) * ρ) ^ p := by
            rw [← ENNReal.tsum_mul_left]
            congr 1; ext j
            rw [ENNReal.mul_rpow_of_nonneg _ _ hp0, wt, ofReal_rr]; ring
          have e2 : ∀ j : ℕ, ‖G x‖ₑ ^ p * (if 1 ≤ 2⁻¹ ^ (K + j) * ρ then (1 : ℝ≥0∞) else 0) ≤
              {x | ‖ψ x‖ ≤ rr (K + j) * ‖G x‖}.indicator (fun x => ‖G x‖ₑ ^ p) x := by
            intro j
            split_ifs with hj
            swap
            · simp
            rw [mul_one, Set.indicator_of_mem]
            change ‖ψ x‖ ≤ rr (K + j) * ‖G x‖
            by_cases hψ0 : ψ x = 0
            · rw [hψ0, norm_zero]; exact mul_nonneg (rr_pos _).le (norm_nonneg _)
            have h0 : ‖ψ x‖ₑ ≠ 0 := by simpa using hψ0
            rw [hρ, ← mul_div_assoc, ENNReal.le_div_iff_mul_le (Or.inl h0) (Or.inl enorm_ne_top),
              one_mul, ← ofReal_rr, ← ofReal_norm, ← ofReal_norm,
              ← ENNReal.ofReal_mul (rr_pos _).le] at hj
            exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (rr_pos _).le (norm_nonneg _))).1 hj
          rw [e1]
          calc _ ≤ ‖G x‖ₑ ^ p * (C * (∑' j : ℕ, A ^ (K + j) *
                (if 1 ≤ 2⁻¹ ^ (K + j) * ρ then 1 else 0) + Q)) := by
                gcongr; exact hsc ρ K κ hK
            _ = C * (∑' j : ℕ, A ^ (K + j) * (‖G x‖ₑ ^ p *
                (if 1 ≤ 2⁻¹ ^ (K + j) * ρ then 1 else 0)) + Q * ‖G x‖ₑ ^ p) := by
                have : ∑' j : ℕ, A ^ (K + j) * (‖G x‖ₑ ^ p *
                    (if 1 ≤ 2⁻¹ ^ (K + j) * ρ then (1 : ℝ≥0∞) else 0)) = ‖G x‖ₑ ^ p *
                    ∑' j : ℕ, A ^ (K + j) * (if 1 ≤ 2⁻¹ ^ (K + j) * ρ then 1 else 0) := by
                  rw [← ENNReal.tsum_mul_left]
                  congr 1; ext j; ring
                rw [this]; ring
            _ ≤ _ := by
                gcongr with j
                exact e2 j
      _ = _ := by
          have m1 : Measurable fun x => ∑' j : ℕ, A ^ (K + j) *
            {x | ‖ψ x‖ ≤ rr (K + j) * ‖G x‖}.indicator (fun x => ‖G x‖ₑ ^ p) x :=
            Measurable.tsum fun j => (hgm _).const_mul _
          have m2 : Measurable fun x => ‖G x‖ₑ ^ p := by fun_prop
          rw [lintegral_const_mul C (f := fun x => ∑' j : ℕ, A ^ (K + j) *
            {x | ‖ψ x‖ ≤ rr (K + j) * ‖G x‖}.indicator (fun x => ‖G x‖ₑ ^ p) x +
            Q * ‖G x‖ₑ ^ p) (m1.add (m2.const_mul _)),
            lintegral_add_right _ (m2.const_mul _), lintegral_const_mul _ m2,
            lintegral_tsum fun j => ((hgm _).const_mul _).aemeasurable]
          congr 3; ext j
          rw [lintegral_const_mul _ (hgm _)]; rfl
  have hF := measurable_modN (p := p) μ (measurable_PG hψ hG)
  calc _ ≤ 2 ^ b * ∑' j : ℕ, ((2 : ℝ≥0∞) ^ b) ^ (κ + j) *
        ∫⁻ h in ball 0 (rr (κ + j)), modN μ p (PG ψ G) h ∂μ := ball_le_sum μ hb0 κ hF
    _ ≤ 2 ^ b * ∑' j : ℕ, (c8 * (((2 : ℝ≥0∞) ^ b) ^ (κ + j) * osc μ p G (rr (κ + j))) +
        c8 * β * (A ^ (κ + j) * W (κ + j))) := by
        gcongr with j
        refine (mul_le_mul_right (near_one μ hp hψ hG hR (rr_pos _)) _).trans (le_of_eq ?_)
        rw [ball_rr, hB, ← hn]
        calc _ = c8 * ((2 ^ n * A) ^ (κ + j) * osc μ p G (rr (κ + j))) +
              (2 ^ n * 2⁻¹ ^ n) ^ (κ + j) * (c8 * β * (A ^ (κ + j) * W (κ + j))) := by ring
          _ = _ := by rw [hd]; simp
    _ ≤ 2 ^ b * (c8 * (g * energy μ p b (rr κ) G) +
        c8 * β * (C * (TT μ p a ψ G K + Q * Gp))) := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
        gcongr
        exact osc_sum μ hp hb0 hb hG κ
    _ = 2 ^ b * c8 * (g * energy μ p b (rr κ) G + β * C * (TT μ p a ψ G K + Q * Gp)) := by ring
    _ ≤ 2 ^ b * c8 * ((g + β * C) * energy μ p b (rr κ) G +
          (g + β * C) * (TT μ p a ψ G K + Q * Gp)) := by
        gcongr
        · exact le_self_add
        · exact le_add_self
    _ = _ := by ring
