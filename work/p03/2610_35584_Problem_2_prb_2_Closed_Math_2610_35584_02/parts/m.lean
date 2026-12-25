
section necessity
variable {d : ℕ}

/-- Coordinate of a sum/translate. -/
lemma single_coord (i : Fin d) (t : ℝ) : (t • (EuclideanSpace.single i (1 : ℝ) : E d)) i = t := by
  simp

lemma single_norm (i : Fin d) (t : ℝ) : ‖t • (EuclideanSpace.single i (1 : ℝ) : E d)‖ = |t| := by
  rw [norm_smul]; simp

/-- Lower bound for the modulus of continuity of a function equal to the sign near `0`. -/
lemma modN_lower {q : ℝ} (hq : 1 ≤ q) (i : Fin d) {F : E d → ℂ} (hF : Measurable F)
    (hs : ∀ x ∈ ball (0 : E d) 1, F x = ((Real.sign (x i) : ℝ) : ℂ)) (h : E d) (hh : ‖h‖ < 1 / 2)
    (hi : 0 < h i) :
    ENNReal.ofReal (h i) * volume {x : E d | ‖x‖ < 1 / 4 ∧ x i ≤ 0} ≤ modN volume q F h := by
  set t := h i with ht
  have hth : t ≤ ‖h‖ := (le_abs_self _).trans (PiLp.norm_apply_le h i)
  set e : E d := EuclideanSpace.single i 1 with he
  set A : Set (E d) := {x | ‖x‖ < 1 / 2 ∧ -t < x i ∧ x i ≤ 0} with hA
  set H : Set (E d) := {x | ‖x‖ < 1 / 4 ∧ x i ≤ 0} with hH
  have hci : Measurable fun x : E d => x i := by fun_prop
  have hAm : MeasurableSet A := by
    have : A = {x : E d | ‖x‖ < 1 / 2} ∩ ({x : E d | -t < x i} ∩ {x : E d | x i ≤ 0}) := rfl
    rw [this]
    exact (measurableSet_lt (by fun_prop) (by fun_prop)).inter
      ((measurableSet_lt (by fun_prop) hci).inter (measurableSet_le hci (by fun_prop)))
  set M := ⌈1 / (4 * t)⌉₊ with hM
  have hcov : H ⊆ ⋃ k ∈ Finset.range M, (fun x => x + ((k : ℝ) * t) • e) ⁻¹' A := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := hx
    have hy : -x i < 1 / 4 := by
      have := (neg_le_abs (x i)).trans (PiLp.norm_apply_le x i)
      linarith
    have hy0 : 0 ≤ -x i := by linarith
    set k := ⌊-x i / t⌋₊ with hk
    have hk1 : (k : ℝ) ≤ -x i / t := Nat.floor_le (by positivity)
    have hk2 : -x i / t < k + 1 := Nat.lt_floor_add_one _
    rw [le_div_iff₀ hi] at hk1
    rw [div_lt_iff₀ hi] at hk2
    simp only [Set.mem_iUnion, Finset.mem_range]
    refine ⟨k, ?_, ?_⟩
    · have h1 : (k : ℝ) < 1 / (4 * t) := by
        rw [lt_div_iff₀ (by positivity)]; linarith
      exact_mod_cast h1.trans_le (Nat.le_ceil _)
    · have hc : (x + ((k : ℝ) * t) • e) i = x i + k * t := by
        rw [PiLp.add_apply, he, single_coord]
      refine ⟨?_, ?_, ?_⟩
      · refine (norm_add_le _ _).trans_lt ?_
        rw [he, single_norm, abs_of_nonneg (by positivity)]
        linarith
      · rw [hc]; linarith
      · rw [hc]; linarith
  have hHA : volume H ≤ M * volume A := by
    refine (measure_mono hcov).trans ((measure_biUnion_finset_le _ _).trans ?_)
    simp only [measure_preimage_add_right]
    simp
  have hMt : t * M ≤ 1 := by
    have h1 : (M : ℝ) < 1 / (4 * t) + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : t * (1 / (4 * t) + 1) = 1 / 4 + t := by field_simp
    nlinarith
  calc _ ≤ ENNReal.ofReal t * (M * volume A) := by gcongr
    _ = ENNReal.ofReal (t * M) * volume A := by
        rw [ENNReal.ofReal_mul hi.le, ENNReal.ofReal_natCast, mul_assoc]
    _ ≤ 1 * volume A := by gcongr; exact ENNReal.ofReal_le_one.2 hMt
    _ = ∫⁻ x, A.indicator 1 x := by rw [one_mul, lintegral_indicator_one hAm]
    _ ≤ _ := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ A
        swap
        · rw [Set.indicator_of_notMem hx]; exact zero_le
        rw [Set.indicator_of_mem hx]
        obtain ⟨hx1, hx2, hx3⟩ := hx
        have b1 : x ∈ ball (0 : E d) 1 := by rw [mem_ball_zero_iff]; linarith
        have b2 : x + h ∈ ball (0 : E d) 1 := by
          rw [mem_ball_zero_iff]; linarith [norm_add_le x h]
        have b3 : 0 < (x + h) i := by rw [PiLp.add_apply]; linarith
        have b4 : Real.sign (x i) ≤ 0 := by
          rcases hx3.eq_or_lt with h0 | h0
          · rw [h0, Real.sign_zero]
          · rw [Real.sign_of_neg h0]; norm_num
        simp only [Pi.one_apply]
        refine ENNReal.one_le_rpow ?_ (by linarith)
        rw [hs _ b1, hs _ b2, Real.sign_of_pos b3, ← Complex.ofReal_sub, ← ofReal_norm,
          Complex.norm_real, ENNReal.one_le_ofReal, Real.norm_eq_abs]
        exact le_trans (by linarith) (le_abs_self _)

/-- The Slobodeckij energy of a function equal to the sign near `0` is infinite. -/
lemma tot_sign {q b : ℝ} (hq : 1 ≤ q) (hb : (d : ℝ) + 1 ≤ b) (i : Fin d) {F : E d → ℂ}
    (hF : Measurable F) (hs : ∀ x ∈ ball (0 : E d) 1, F x = ((Real.sign (x i) : ℝ) : ℂ)) :
    tot volume q b F = ∞ := by
  have hb0 : 0 < b := by
    have : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    linarith
  haveI : Nonempty (Fin d) := ⟨i⟩
  have hfr : Module.finrank ℝ (E d) = d := by simp
  by_contra hne
  set H : Set (E d) := {x | ‖x‖ < 1 / 4 ∧ x i ≤ 0} with hH
  have hH0 : volume H ≠ 0 := by
    have ho : IsOpen {x : E d | ‖x‖ < 1 / 4 ∧ x i < 0} :=
      IsOpen.and (isOpen_lt (by fun_prop) (by fun_prop)) (isOpen_lt (by fun_prop) (by fun_prop))
    have hne : ({x : E d | ‖x‖ < 1 / 4 ∧ x i < 0}).Nonempty := by
      refine ⟨(-(1 / 8) : ℝ) • EuclideanSpace.single i 1, ?_, ?_⟩
      · rw [single_norm]; norm_num
      · rw [single_coord]; norm_num
    refine fun h0 => (ho.measure_pos volume hne).ne' (measure_mono_null ?_ h0)
    exact fun x hx => ⟨hx.1, hx.2.le⟩
  set β := volume (ball (0 : E d) 1) with hβ
  have hβ0 : β ≠ 0 := (measure_ball_pos volume _ one_pos).ne'
  set c : ℝ≥0∞ := (4⁻¹ * volume H) * (4⁻¹ ^ d * β) with hc
  have hc0 : c ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by simp) hH0) (mul_ne_zero (pow_ne_zero _ (by simp)) hβ0)
  have hlow : ∀ j : ℕ, c ≤ ((2 : ℝ≥0∞) ^ b) ^ (1 + j) *
      ∫⁻ h in ball 0 (rr (1 + j)), modN volume q F h := by
    intro j
    set k := 1 + j with hk
    have hrk : rr k ≤ 1 / 2 := by
      have := rr_anti (show 1 ≤ k by omega)
      simpa [rr] using this
    have hr0 := rr_pos k
    set z : E d := (rr k / 2) • EuclideanSpace.single i 1 with hz
    have hsub : ball z (rr k / 4) ⊆ ball 0 (rr k) := by
      intro h hh
      rw [mem_ball_iff_norm] at hh
      rw [mem_ball_zero_iff]
      have h1 : ‖z‖ = rr k / 2 := by rw [hz, single_norm, abs_of_pos (by positivity)]
      have h2 := norm_add_le (h - z) z
      rw [sub_add_cancel] at h2
      linarith
    have h4 : ENNReal.ofReal (rr k / 4) = 4⁻¹ * ENNReal.ofReal (rr k) := by
      rw [div_eq_mul_inv, mul_comm, ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_inv_of_pos (by norm_num)]
      simp
    have h3 : ∫⁻ h in ball 0 (rr k), modN volume q F h ≥
        ENNReal.ofReal (rr k / 4) * volume H * volume (ball z (rr k / 4)) := by
      calc ENNReal.ofReal (rr k / 4) * volume H * volume (ball z (rr k / 4)) =
            ∫⁻ _ in ball z (rr k / 4), ENNReal.ofReal (rr k / 4) * volume H := by
            rw [setLIntegral_const]
        _ ≤ ∫⁻ h in ball z (rr k / 4), modN volume q F h := by
            refine setLIntegral_mono' measurableSet_ball fun h hh => ?_
            have h5 : ‖h‖ < rr k := mem_ball_zero_iff.1 (hsub hh)
            have h6 : rr k / 4 ≤ h i := by
              rw [mem_ball_iff_norm] at hh
              have h7 := (neg_le_abs ((h - z) i)).trans (PiLp.norm_apply_le (h - z) i)
              have h8 : (h - z) i = h i - rr k / 2 := by
                rw [PiLp.sub_apply, hz, single_coord]
              rw [h8] at h7
              linarith
            refine le_trans ?_ (modN_lower hq i hF hs h (by linarith) (by linarith))
            gcongr
        _ ≤ _ := lintegral_mono_set hsub
    refine le_trans ?_ (mul_le_mul_right h3 _)
    rw [Measure.addHaar_ball_of_pos volume _ (by positivity : 0 < rr k / 4), hfr,
      ENNReal.ofReal_pow (by positivity), h4]
    have hone : (1 : ℝ≥0∞) ≤ ((2 : ℝ≥0∞) ^ b) ^ k * ENNReal.ofReal (rr k) ^ (d + 1) := by
      have e1 : (2 : ℝ≥0∞) ^ (d + 1) * 2⁻¹ ^ (d + 1) = 1 := by
        rw [← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow]
      calc (1 : ℝ≥0∞) = ((2 : ℝ≥0∞) ^ (d + 1)) ^ k * (2⁻¹ ^ k) ^ (d + 1) := by
            rw [← pow_mul 2⁻¹, mul_comm k, pow_mul 2⁻¹, ← mul_pow, e1, one_pow]
        _ ≤ _ := by
            rw [ofReal_rr]
            gcongr
            rw [← ENNReal.rpow_natCast]
            refine ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) ?_
            push_cast; exact hb
    calc c = 1 * c := (one_mul _).symm
      _ ≤ (((2 : ℝ≥0∞) ^ b) ^ k * ENNReal.ofReal (rr k) ^ (d + 1)) * c := by gcongr
      _ = _ := by rw [hc]; ring
  have h1 := sum_ball volume hb0 1 (measurable_modN (p := q) volume hF)
  have h2 : geo (2 ^ b) * ∫⁻ h in ball (0 : E d) (rr 1), ‖h‖ₑ ^ (-b) * modN volume q F h ≠ ∞ :=
    ENNReal.mul_ne_top (geo_ne_top (one_lt_two_rpow hb0))
      (ne_top_of_le_ne_top hne (energy_le_tot volume q b (rr 1) F))
  refine h2 (top_le_iff.1 (le_trans ?_ h1))
  rw [← ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ) hc0]
  exact ENNReal.tsum_le_tsum hlow

/-- A function equal to the sign near `0` has no weak gradient. -/
lemma no_weakGrad_sign (i : Fin d) {F : E d → ℂ} {g : Fin d → E d → ℂ} (hF : Measurable F)
    (hs : ∀ x ∈ ball (0 : E d) 1, F x = ((Real.sign (x i) : ℝ) : ℂ)) : ¬ IsWeakGrad F g := by
  intro hW0
  set e : E d := EuclideanSpace.single i 1 with he
  -- measurable representative of the gradient
  set g' : Fin d → E d → ℂ := fun j => (hW0.2 j).1.aestronglyMeasurable.mk (g j) with hg'
  have hgm : ∀ j, Measurable (g' j) := fun j =>
    (hW0.2 j).1.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hW : IsWeakGrad F g' := hW0.congr (ae_eq_refl _) fun j =>
    (hW0.2 j).1.aestronglyMeasurable.ae_eq_mk
  have hd0 : ∀ φ : E d → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ →
      ∫ x, ((fderiv ℝ φ x e : ℝ) : ℂ) = 0 := by
    intro φ hφ hc
    have h1 := (isWeakGrad_smooth (d := d) (f := fun _ => (1 : ℂ)) contDiff_const).2 i |>.2 φ hφ hc
    simpa using h1
  -- the derivative vanishes on both sides
  have hside : ∀ (U : Set (E d)) (c : ℂ), IsOpen U → (∀ x ∈ U, F x = c) →
      ∀ᵐ x, x ∈ U → g' i x = 0 := by
    intro U c hU hc
    refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero ((hW.2 i).1.locallyIntegrableOn _) ?_
    intro φ hφ hφc hφU
    have h1 := (hW.2 i).2 φ hφ hφc
    simp only [Complex.real_smul]
    have h2 : ∀ x, ((fderiv ℝ φ x e : ℝ) : ℂ) * F x = c * ((fderiv ℝ φ x e : ℝ) : ℂ) := by
      intro x
      by_cases hx : x ∈ U
      · rw [hc x hx, mul_comm]
      · have : fderiv ℝ φ x = 0 := by
          by_contra hne
          exact hx (hφU (support_fderiv_subset ℝ hne))
        simp [this]
    simp only [← he, h2] at h1
    rw [integral_const_mul, hd0 φ hφ hφc, mul_zero] at h1
    exact neg_eq_zero.1 h1.symm
  have hcc : Continuous fun x : E d => x i := by fun_prop
  have h1 := hside {x | ‖x‖ < 1 ∧ 0 < x i} 1
    (IsOpen.and (isOpen_lt (by fun_prop) (by fun_prop)) (isOpen_lt (by fun_prop) (by fun_prop)))
    fun x hx => by rw [hs x (mem_ball_zero_iff.2 hx.1), Real.sign_of_pos hx.2]; simp
  have h2 := hside {x | ‖x‖ < 1 ∧ x i < 0} (-1)
    (IsOpen.and (isOpen_lt (by fun_prop) (by fun_prop)) (isOpen_lt (by fun_prop) (by fun_prop)))
    fun x hx => by rw [hs x (mem_ball_zero_iff.2 hx.1), Real.sign_of_neg hx.2]; simp
  have h3 : ∀ᵐ x : E d, x i ≠ 0 := by
    have h4 := Measure.addHaar_submodule (volume : Measure (E d))
      (LinearMap.ker ((EuclideanSpace.proj i : E d →L[ℝ] ℝ) : E d →ₗ[ℝ] ℝ)) (by
        intro htop
        have : e ∈ LinearMap.ker ((EuclideanSpace.proj i : E d →L[ℝ] ℝ) : E d →ₗ[ℝ] ℝ) := by
          rw [htop]; trivial
        simp [he] at this)
    rw [ae_iff]
    refine measure_mono_null (fun x hx => ?_) h4
    simpa using hx
  have hg0 : ∀ᵐ x : E d, x ∈ ball (0 : E d) 1 → g' i x = 0 := by
    filter_upwards [h1, h2, h3] with x a1 a2 a3 hx
    rw [mem_ball_zero_iff] at hx
    rcases lt_or_gt_of_ne a3 with h0 | h0
    · exact a2 ⟨hx, h0⟩
    · exact a1 ⟨hx, h0⟩
  -- the fundamental theorem of calculus gives a contradiction
  set h : E d := (1 / 2 : ℝ) • e with hh
  have hhn : ‖h‖ = 1 / 2 := by rw [hh, single_norm]; norm_num
  have hGm := measurable_opG hgm
  have hap : ∀ y, opG g' y h = ((1 / 2 : ℝ) : ℂ) * g' i y := by
    intro y; rw [hh, map_smul, opG_single, Complex.real_smul]
  set B : Set (E d) := {x | ‖x‖ < 1 / 4 ∧ x i < 0} with hB
  have hB1 : IsOpen B :=
    IsOpen.and (isOpen_lt (by fun_prop) (by fun_prop)) (isOpen_lt (by fun_prop) (by fun_prop))
  have hm : Measurable fun z : E d × ℝ => ‖g' i (z.1 + z.2 • h)‖ₑ := by
    have := hgm i
    fun_prop
  have hz : ∫⁻ x in B, (∫⁻ s in Icc (0 : ℝ) 1, ‖g' i (x + s • h)‖ₑ) = 0 := by
    rw [lintegral_lintegral_swap hm.aemeasurable]
    rw [setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Icc]
    · simp
    intro s hs1
    dsimp only
    rw [setLIntegral_eq_zero_iff hB1.measurableSet (by have := hgm i; fun_prop)]
    have h5 := (measurePreserving_add_right (volume : Measure (E d)) (s • h)).quasiMeasurePreserving.ae hg0
    filter_upwards [h5] with x hx hxB
    have : x + s • h ∈ ball (0 : E d) 1 := by
      rw [mem_ball_zero_iff]
      have h6 : ‖s • h‖ ≤ 1 / 2 := by
        rw [norm_smul, hhn, Real.norm_eq_abs, abs_of_nonneg hs1.1]
        linarith [hs1.2]
      linarith [norm_add_le x (s • h), hxB.1]
    rw [hx this]; simp
  have hz2 : ∀ᵐ x, x ∈ B → (∫⁻ s in Icc (0 : ℝ) 1, ‖g' i (x + s • h)‖ₑ) = 0 := by
    rwa [setLIntegral_eq_zero_iff hB1.measurableSet hm.lintegral_prod_right'] at hz
  have hcontra : ∀ᵐ x, x ∉ {x : E d | ‖x‖ < 1 / 4 ∧ -(1 / 4) < x i ∧ x i < 0} := by
    filter_upwards [hz2, ftc volume hF hGm hW.wg h] with x hx1 hx2 hxB
    obtain ⟨b1, b2, b3⟩ := hxB
    have c1 : F x = -1 := by
      rw [hs x (by rw [mem_ball_zero_iff]; linarith), Real.sign_of_neg b3]; simp
    have c2 : F (x + h) = 1 := by
      have h7 : (x + h) i = x i + 1 / 2 := by rw [PiLp.add_apply, hh, single_coord]
      rw [hs _ (by rw [mem_ball_zero_iff]; linarith [norm_add_le x h]), h7,
        Real.sign_of_pos (by linarith)]; simp
    have c3 : ∫ s in Icc (0 : ℝ) 1, opG g' (x + s • h) h = 0 := by
      simp only [hap]
      rw [integral_const_mul]
      have h8 : ‖∫ s in Icc (0 : ℝ) 1, g' i (x + s • h)‖ₑ ≤ 0 :=
        (enorm_integral_le_lintegral_enorm _).trans (hx1 ⟨b1, b3⟩).le
      rw [enorm_eq_zero.1 (le_antisymm h8 zero_le), mul_zero]
    rw [c1, c2, c3] at hx2
    norm_num at hx2
  have ho : IsOpen {x : E d | ‖x‖ < 1 / 4 ∧ -(1 / 4) < x i ∧ x i < 0} :=
    IsOpen.and (isOpen_lt (by fun_prop) (by fun_prop))
      (IsOpen.and (isOpen_lt (by fun_prop) (by fun_prop)) (isOpen_lt (by fun_prop) (by fun_prop)))
  have hne : ({x : E d | ‖x‖ < 1 / 4 ∧ -(1 / 4) < x i ∧ x i < 0}).Nonempty := by
    refine ⟨(-(1 / 8) : ℝ) • EuclideanSpace.single i 1, ?_, ?_, ?_⟩
    · rw [single_norm]; norm_num
    · rw [single_coord]; norm_num
    · rw [single_coord]; norm_num
  refine (ho.measure_pos volume hne).ne' ?_
  simpa [ae_iff] using hcontra

/-- The cutoff. -/
noncomputable def cut : ContDiffBump (0 : E d) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The test function `χ(x) (x_i + c)`. -/
noncomputable def tst (i : Fin d) (c : ℝ) : E d → ℂ :=
  fun x => (((cut (d := d)) x * (x i + c) : ℝ) : ℂ)

lemma cut_smooth : ContDiff ℝ (⊤ : ℕ∞) (fun x : E d => (((cut (d := d)) x : ℝ) : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (cut (d := d)).contDiff

lemma cut_supp : HasCompactSupport (fun x : E d => (((cut (d := d)) x : ℝ) : ℂ)) :=
  (cut (d := d)).hasCompactSupport.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)

lemma tst_smooth (i : Fin d) (c : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (tst i c) := by
  refine Complex.ofRealCLM.contDiff.comp ((cut (d := d)).contDiff.mul ?_)
  exact ((EuclideanSpace.proj i : E d →L[ℝ] ℝ).contDiff).add contDiff_const

lemma tst_supp (i : Fin d) (c : ℝ) : HasCompactSupport (tst (d := d) i c) := by
  have h := (cut (d := d)).hasCompactSupport.mul_right (f' := fun x : E d => x i + c)
  exact h.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp)

/-- The gradient of the test function. -/
noncomputable def tstG (i : Fin d) (c : ℝ) : Fin d → E d → ℂ :=
  fun j x => fderiv ℝ (tst i c) x (EuclideanSpace.single j 1)

lemma phase_tst (i : Fin d) (c : ℝ) (x : E d) (hx : x ∈ ball (0 : E d) 1) :
    phaseGrad (tst i c) (tstG i c) i x = ((Real.sign (x i + c) : ℝ) : ℂ) := by
  have h1 : tst (d := d) i c =ᶠ[𝓝 x] fun x => ((x i + c : ℝ) : ℂ) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    have : (cut (d := d)) y = 1 := (cut (d := d)).one_of_mem_closedBall (ball_subset_closedBall hy)
    simp only [tst, this, one_mul]
  have h2 : tstG (d := d) i c i x = 1 := by
    have h3 : HasFDerivAt (fun x : E d => x i + c) (EuclideanSpace.proj i : E d →L[ℝ] ℝ) x :=
      ((EuclideanSpace.proj i : E d →L[ℝ] ℝ).hasFDerivAt).add_const c
    have h4 := (Complex.ofRealCLM.hasFDerivAt (x := x i + c)).comp x h3
    simp only [tstG]
    rw [h1.fderiv_eq, show (fun x : E d => ((x i + c : ℝ) : ℂ)) =
      Complex.ofRealCLM ∘ fun x : E d => x i + c from rfl, h4.fderiv]
    simp
  have h3 : tst (d := d) i c x = ((x i + c : ℝ) : ℂ) := h1.eq_of_nhds
  unfold phaseGrad
  rw [h2, h3]
  set t := x i + c
  rcases lt_trichotomy t 0 with h | h | h
  · rw [if_neg (by exact_mod_cast h.ne), Real.sign_of_neg h, Complex.conj_ofReal,
      Complex.norm_real, Real.norm_eq_abs, abs_of_neg h]
    have : (t : ℂ) ≠ 0 := by exact_mod_cast h.ne
    push_cast; field_simp
  · rw [if_pos (by exact_mod_cast h), h, Real.sign_zero]; simp
  · rw [if_neg (by exact_mod_cast h.ne'), Real.sign_of_pos h, Complex.conj_ofReal,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos h]
    have : (t : ℂ) ≠ 0 := by exact_mod_cast h.ne'
    push_cast; field_simp

lemma phase_meas (i : Fin d) (c : ℝ) : Measurable (phaseGrad (tst (d := d) i c) (tstG i c) i) := by
  have h1 : Measurable (tst (d := d) i c) := (tst_smooth i c).continuous.measurable
  have h2 : ∀ j, Measurable (tstG (d := d) i c j) := fun j => by
    have : Continuous (fderiv ℝ (tst (d := d) i c)) := (tst_smooth i c).continuous_fderiv (by simp)
    exact (by unfold tstG; fun_prop : Continuous (tstG (d := d) i c j)).measurable
  have h3 : phaseGrad (tst (d := d) i c) (tstG i c) i = fun x =>
      PG (tst i c) (opG (tstG i c)) x (EuclideanSpace.single i 1) :=
    funext fun x => phaseGrad_eq _ _ i x
  rw [h3]
  exact (ContinuousLinearMap.apply ℝ ℂ
    (EuclideanSpace.single i (1 : ℝ) : E d)).continuous.measurable.comp
    (measurable_PG h1 (measurable_opG h2))

theorem necessity (hd : 1 ≤ d) {s : ℝ} {p : ℝ≥0∞} (hs : 1 ≤ s) (hp : 1 ≤ p)
    (hC : PhaseGradContinuous d s p) : p ≠ ∞ ∧ s < 1 + 1 / p.toReal := by
  obtain ⟨hC1, hC2⟩ := hC
  let i : Fin d := ⟨0, hd⟩
  have hfr0 := Int.fract_nonneg s
  have hfr1 := Int.fract_lt_one s
  have hWc : ∀ c : ℝ, IsWeakGrad (tst (d := d) i c) (tstG i c) := fun c =>
    isWeakGrad_smooth (tst_smooth i c)
  have hNc : ∀ c : ℝ, sobolevNorm s p (tst (d := d) i c) < ∞ := fun c =>
    aux_finite hd hfr0 hfr1 hp _ (tst_smooth i c) (tst_supp i c)
  have hpt : p ≠ ∞ := by
    rintro rfl
    let c : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
    have hc0 : ∀ n, 0 < c n := fun n => by positivity
    have hct : Tendsto c atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    set χ : E d → ℂ := fun x => (((cut (d := d)) x : ℝ) : ℂ) with hχ
    have hdiff : ∀ n, tst (d := d) i (c n) - tst i 0 = ((c n : ℝ) : ℂ) • χ := by
      intro n; ext x
      simp only [Pi.sub_apply, Pi.smul_apply, tst, hχ, smul_eq_mul]
      push_cast; ring
    have hNχ : sobolevNorm s ∞ χ ≠ ∞ := (aux_finite hd hfr0 hfr1 hp _ cut_smooth cut_supp).ne
    have hlim : Tendsto (fun n => sobolevNorm s ∞ (tst (d := d) i (c n) - tst i 0)) atTop
        (𝓝 0) := by
      have h1 : Tendsto (fun n => ENNReal.ofReal (c n) * sobolevNorm s ∞ χ) atTop (𝓝 0) := by
        have := ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hct) (Or.inr hNχ)
        simpa using this
      refine tendsto_sq h1 fun n => ?_
      rw [hdiff]
      have hcn : ((c n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (hc0 n).ne'
      refine (aux_smul hcn _ χ).trans (le_of_eq ?_)
      rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hc0 n)]
      rfl
    have h2 := hC2 (tst i 0) (tstG i 0) (fun n => tst i (c n)) (fun n => tstG i (c n)) (hWc 0)
      (fun n => hWc _) (hNc 0) (fun n => hNc _) hlim i
    obtain ⟨n, hn⟩ := ((ENNReal.tendsto_nhds_zero.1 h2) (1 / 2) (by simp)).exists
    have h3 := (aux_ge _ _).trans hn
    set Δ := phaseGrad (tst (d := d) i (c n)) (tstG i (c n)) i - phaseGrad (tst i 0) (tstG i 0) i
      with hΔ
    have hΔm : Measurable Δ := (phase_meas i (c n)).sub (phase_meas i 0)
    have h4 : ∀ᵐ x, ‖Δ x‖ₑ ≤ 1 / 2 := by
      filter_upwards [enorm_ae_le_eLpNormEssSup Δ volume] with x hx
      refine hx.trans ?_
      rwa [eLpNorm_exponent_top hΔm.aestronglyMeasurable] at h3
    set B : Set (E d) := {x | ‖x‖ < 1 ∧ -c n < x i ∧ x i < 0} with hB
    have hcc : Continuous fun x : E d => x i := by fun_prop
    have ho : IsOpen B := IsOpen.and (isOpen_lt (by fun_prop) (by fun_prop))
      (IsOpen.and (isOpen_lt (by fun_prop) (by fun_prop)) (isOpen_lt (by fun_prop) (by fun_prop)))
    have hc1 : c n ≤ 1 := by
      simp only [c]; rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hne : B.Nonempty := by
      have := hc0 n
      refine ⟨(-(c n / 2) : ℝ) • EuclideanSpace.single i 1, ?_, ?_, ?_⟩
      · rw [single_norm, abs_neg, abs_of_pos (by positivity)]; linarith
      · rw [single_coord]; linarith
      · rw [single_coord]; linarith
    refine (ho.measure_pos volume hne).ne' ?_
    have h5 : ∀ᵐ x, x ∉ B := by
      filter_upwards [h4] with x hx hxB
      obtain ⟨b1, b2, b3⟩ := hxB
      have hb : x ∈ ball (0 : E d) 1 := mem_ball_zero_iff.2 b1
      rw [hΔ, Pi.sub_apply, phase_tst i _ x hb, phase_tst i _ x hb, add_zero,
        Real.sign_of_neg b3, Real.sign_of_pos (by linarith), ← Complex.ofReal_sub, ← ofReal_norm,
        Complex.norm_real] at hx
      have h6 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ‖(1 : ℝ) - -1‖ := by
        rw [ENNReal.one_le_ofReal]; norm_num
      have h7 := h6.trans hx
      norm_num at h7
    simpa [ae_iff] using h5
  refine ⟨hpt, ?_⟩
  have hp1 : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]; exact (ENNReal.toReal_le_toReal (by simp) hpt).2 hp
  have hq0 : 0 < p.toReal := by linarith
  by_contra hsp
  push Not at hsp
  have h1 := hC1 (tst i 0) (tstG i 0) (hWc 0) (hNc 0) i
  have hs0 : ∀ x ∈ ball (0 : E d) 1, phaseGrad (tst (d := d) i 0) (tstG i 0) i x =
      ((Real.sign (x i) : ℝ) : ℂ) := fun x hx => by rw [phase_tst i 0 x hx, add_zero]
  have hm := phase_meas (d := d) i 0
  rw [sobolevNorm] at h1
  rcases Nat.eq_zero_or_pos ⌊s - 1⌋₊ with h0 | h0
  · rw [h0] at h1
    have h2 := (ENNReal.add_lt_top.1 h1).2
    rw [Nat.floor_eq_zero] at h0
    have hfr : Int.fract (s - 1) = s - 1 := by rw [Int.fract_eq_self]; constructor <;> linarith
    rw [hfr] at h2
    have hσ : 0 < s - 1 := by
      have : 0 < 1 / p.toReal := by positivity
      linarith
    have h3 := slob_rpow hσ hp hpt hm
    rw [tot_sign hp1 ?_ i hm hs0] at h3
    · exact ne_top_of_rpow (q := 1) one_pos (by simpa using h2.ne) (by
        by_contra hne
        exact ENNReal.rpow_ne_top_of_nonneg hq0.le hne h3)
    · have : 1 / p.toReal ≤ s - 1 := by linarith
      rw [div_le_iff₀ hq0] at this
      linarith
  · obtain ⟨m, hm1⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
    rw [hm1] at h1
    have h2 := (ENNReal.add_lt_top.1 h1).2
    obtain ⟨g, hg⟩ := iInf_lt_iff.1 h2
    obtain ⟨hg1, _⟩ := iInf_lt_iff.1 hg
    exact no_weakGrad_sign i hm hs0 hg1

end necessity

theorem solution : Statement := by
  intro d s p hd hs hp
  exact ⟨necessity hd hs hp, fun h => sufficiency hd hs hp h.1 h.2⟩
