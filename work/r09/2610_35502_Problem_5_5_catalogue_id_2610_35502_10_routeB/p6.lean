lemma shift_int (c s : ℝ) (hc : |c| ≤ 1) (hs : |s| ≤ 1) (F : Finset ℕ) (m : ℕ) :
    ∫ y, (Ef c s F y - Ef c s F (y + (m : ℝ) * c)) ^ 2 ≤
      m ^ 2 * ∫ y, (Ef c s F y - Ef c s F (y + c)) ^ 2 := by
  have ii : ∀ i : ℕ, Integrable fun y =>
      (Ef c s F (y + (i : ℝ) * c) - Ef c s F (y + (i : ℝ) * c + c)) ^ 2 := fun i =>
    (D_int c s hc hs F c).comp_add_right ((i : ℝ) * c)
  have h : ∫ y, (Ef c s F y - Ef c s F (y + (m : ℝ) * c)) ^ 2 ≤ ∫ y, (m : ℝ) *
      ∑ i ∈ Finset.range m, (Ef c s F (y + (i : ℝ) * c) - Ef c s F (y + (i : ℝ) * c + c)) ^ 2 := by
    refine integral_mono (D_int c s hc hs F _)
      ((integrable_finsetSum _ fun i _ => ii i).const_mul _) fun y => ?_
    have h1 := Finset.sum_range_sub' (fun i : ℕ => Ef c s F (y + (i : ℝ) * c)) m
    have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.range m)
      (f := fun i : ℕ => Ef c s F (y + (i : ℝ) * c) - Ef c s F (y + ((i + 1 : ℕ) : ℝ) * c))
    rw [h1, Finset.card_range] at h2
    simp only [Nat.cast_zero, zero_mul, add_zero] at h2
    refine h2.trans (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show y + ((i + 1 : ℕ) : ℝ) * c = y + (i : ℝ) * c + c by push_cast; ring]
  refine h.trans (le_of_eq ?_)
  rw [integral_const_mul, integral_finsetSum _ fun i _ => ii i]
  have e : ∀ i ∈ Finset.range m, ∫ y,
      (Ef c s F (y + (i : ℝ) * c) - Ef c s F (y + (i : ℝ) * c + c)) ^ 2 =
      ∫ y, (Ef c s F y - Ef c s F (y + c)) ^ 2 := fun i _ =>
    integral_add_right_eq_self (fun y => (Ef c s F y - Ef c s F (y + c)) ^ 2) ((i : ℝ) * c)
  rw [Finset.sum_congr rfl e]
  simp; ring

lemma tonelli (q : ℝ → ℝ≥0∞) (hq : Measurable q) (H : ℝ) :
    Measurable (fun x => ∫⁻ y in Set.Icc (x - H) (x + H), q y) ∧
    ∫⁻ x, ∫⁻ y in Set.Icc (x - H) (x + H), q y = ENNReal.ofReal (2 * H) * ∫⁻ y, q y := by
  have hS : MeasurableSet {z : ℝ × ℝ | z.1 - H ≤ z.2 ∧ z.2 ≤ z.1 + H} :=
    (measurableSet_le (measurable_fst.sub_const H) measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.add_const H))
  have hm : Measurable ({z : ℝ × ℝ | z.1 - H ≤ z.2 ∧ z.2 ≤ z.1 + H}.indicator fun z => q z.2) :=
    (hq.comp measurable_snd).indicator hS
  have e : ∀ x, ∫⁻ y in Set.Icc (x - H) (x + H), q y =
      ∫⁻ y, ({z : ℝ × ℝ | z.1 - H ≤ z.2 ∧ z.2 ≤ z.1 + H}.indicator fun z => q z.2) (x, y) := by
    intro x
    rw [← lintegral_indicator measurableSet_Icc]
    rfl
  simp_rw [e]
  refine ⟨hm.lintegral_prod_right', ?_⟩
  rw [lintegral_lintegral_swap (f := fun x y =>
    ({z : ℝ × ℝ | z.1 - H ≤ z.2 ∧ z.2 ≤ z.1 + H}.indicator fun z => q z.2) (x, y)) hm.aemeasurable, ← lintegral_const_mul _ hq]
  refine lintegral_congr fun y => ?_
  have e2 : ∀ x, ({z : ℝ × ℝ | z.1 - H ≤ z.2 ∧ z.2 ≤ z.1 + H}.indicator fun z => q z.2) (x, y) =
      (Set.Icc (y - H) (y + H)).indicator (fun _ => q y) x := by
    intro x
    by_cases h : x ∈ Set.Icc (y - H) (y + H)
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem]
      exact ⟨by linarith [h.2], by linarith [h.1]⟩
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem]
      rintro ⟨h1, h2⟩
      exact h ⟨by simp only at h2; linarith, by simp only at h1; linarith⟩
  simp_rw [e2]
  rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc, mul_comm]
  congr 2; ring

lemma crowd {F T0 L : Finset ℕ} {k l ν M0 : ℕ} (h : Blk F T0 L k l ν) (hM : 1 ≤ M0)
    {c s : ℝ} (hc : |c| ≤ 1) (hs : |s| ≤ 1) :
    volume {x : ℝ | M0 < ((near c s F (4 * ν ^ 2 + 10) x).image (cls k l)).card} ≤
      ENNReal.ofReal (32 * (k ^ 2 * l ^ 2 * T0.card ^ 2) / M0) := by
  set ρ : ℕ := k ^ 2 * l ^ 2 with hρ
  have hk := h.hk
  have hl := h.hl
  have hρ1 : 1 ≤ ρ := Nat.mul_pos (by positivity) (by positivity)
  have hρν : ν ^ 2 ≤ ρ := by rw [hρ, ← mul_pow]; exact Nat.pow_le_pow_left h.h6 2
  have hρ1r : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ1
  have hρνr : (ν : ℝ) ^ 2 ≤ ρ := by exact_mod_cast hρν
  set H : ℝ := 4 * ν ^ 2 + 10 with hH
  have hHρ : H ≤ 14 * ρ := by linarith
  let J : ℕ × ℕ → Set ℝ := fun q => Set.Icc (ρ * vl c s q - 16 * ρ) (ρ * vl c s q + 16 * ρ)
  let g : ℝ → ℝ≥0∞ := fun x => ∑ q ∈ T0 ×ˢ T0, (J q).indicator (fun _ => 1) x
  have hg : Measurable g := Finset.measurable_fun_sum _ fun q _ =>
    measurable_const.indicator measurableSet_Icc
  have hgi : ∫⁻ x, g x = (T0.card ^ 2 : ℕ) * ENNReal.ofReal (32 * ρ) := by
    simp only [g]
    rw [lintegral_finsetSum _ fun q _ => measurable_const.indicator measurableSet_Icc]
    have : ∀ q ∈ T0 ×ˢ T0, ∫⁻ x, (J q).indicator (fun _ => (1 : ℝ≥0∞)) x = ENNReal.ofReal (32 * ρ) := by
      intro q _
      rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc, one_mul]
      congr 1; ring
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_product, nsmul_eq_mul, sq]
  have hsub : {x : ℝ | M0 < ((near c s F H x).image (cls k l)).card} ⊆ {x | (M0 : ℝ≥0∞) ≤ g x} := by
    intro x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    have h1 : (near c s F H x).image (cls k l) ⊆ (T0 ×ˢ T0).filter fun q => x ∈ J q := by
      intro a ha
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 ha
      obtain ⟨p1, p2⟩ := Finset.mem_filter.1 hp
      rw [Finset.mem_product] at p1
      refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨h.h2 _ p1.1, h.h2 _ p1.2⟩, ?_⟩
      have a1 : ((ρ * (p.1 / ρ) + p.1 % ρ : ℕ) : ℝ) = p.1 := by rw [Nat.div_add_mod]
      have a2 : ((ρ * (p.2 / ρ) + p.2 % ρ : ℕ) : ℝ) = p.2 := by rw [Nat.div_add_mod]
      have a3 : ((p.1 % ρ : ℕ) : ℝ) ≤ ρ := by exact_mod_cast (Nat.mod_lt p.1 hρ1).le
      have a4 : ((p.2 % ρ : ℕ) : ℝ) ≤ ρ := by exact_mod_cast (Nat.mod_lt p.2 hρ1).le
      have a5 : |c * ((p.1 % ρ : ℕ) : ℝ)| ≤ ρ := by
        rw [abs_mul, Nat.abs_cast]; exact (mul_le_of_le_one_left (Nat.cast_nonneg _) hc).trans a3
      have a6 : |s * ((p.2 % ρ : ℕ) : ℝ)| ≤ ρ := by
        rw [abs_mul, Nat.abs_cast]; exact (mul_le_of_le_one_left (Nat.cast_nonneg _) hs).trans a4
      have e : vl c s p = ρ * vl c s (cls k l p) + c * ((p.1 % ρ : ℕ) : ℝ) + s * ((p.2 % ρ : ℕ) : ℝ) := by
        unfold vl cls
        simp only [← hρ]
        push_cast at a1 a2 ⊢
        linear_combination (-c) * a1 - s * a2
      rw [e] at p2
      rw [abs_le] at p2 a5 a6
      exact ⟨by linarith [p2.1, p2.2, a5.1, a5.2, a6.1, a6.2], by linarith [p2.1, p2.2, a5.1, a5.2, a6.1, a6.2]⟩
    have h2 := hx.le.trans (Finset.card_le_card h1)
    have h3 : g x = (((T0 ×ˢ T0).filter fun q => x ∈ J q).card : ℝ≥0∞) := by
      simp only [g, Set.indicator_apply]
      rw [Finset.sum_ite]; simp
    rw [h3]; exact_mod_cast h2
  have hmk := mul_meas_ge_le_lintegral (μ := volume) hg (M0 : ℝ≥0∞)
  have hM0 : (M0 : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : M0 ≠ 0)
  refine (measure_mono hsub).trans ?_
  have hM0r : (0 : ℝ) < M0 := by exact_mod_cast hM
  rw [ENNReal.ofReal_div_of_pos hM0r, ENNReal.ofReal_natCast,
    ENNReal.le_div_iff_mul_le (Or.inl hM0) (Or.inl (ENNReal.natCast_ne_top _)), mul_comm]
  refine hmk.trans (le_of_eq ?_)
  rw [hgi, show (32 : ℝ) * ((k : ℝ) ^ 2 * l ^ 2 * T0.card ^ 2) = ((T0.card ^ 2 : ℕ) : ℝ) * (32 * ρ) by
    rw [hρ]; push_cast; ring, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

lemma glob (M0 : ℕ) (hM : 1 ≤ M0) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F T0 L : Finset ℕ) (k l : ℕ) (_ : Blk F T0 L k l (7 * M0))
      (c s : ℝ) (_ : |c| ≤ 1) (_ : |s| ≤ 1) (_ : Gen k l (7 * M0) η c s),
      volume {x : ℝ | ∃ p ∈ F ×ˢ F, |vl c s p - x| ≤ 2} ≤
      ENNReal.ofReal (32 * (k ^ 2 * l ^ 2 * T0.card ^ 2) / M0 +
        C * ∫ y, (Ef c s F y - Ef c s F (y + c)) ^ 2) := by
  obtain ⟨κ, hκ, hloc⟩ := loc M0 hM η hη hη1
  set ν := 7 * M0 with hν
  set H : ℝ := 4 * (ν : ℝ) ^ 2 + 10 with hH
  have hH0 : 0 < H := by positivity
  have hν0 : (0 : ℝ) < ν := by exact_mod_cast (by omega : 0 < ν)
  refine ⟨2 * H * (ν ^ 2 * (ν ^ 2) ^ 2) / κ, by positivity, ?_⟩
  intro F T0 L k l h c s hc hs hg
  set Dc := ∫ y, (Ef c s F y - Ef c s F (y + c)) ^ 2 with hDc
  have hD0 : 0 ≤ Dc := integral_nonneg fun y => sq_nonneg _
  let q : ℝ → ℝ := fun y => ∑ a ∈ Finset.range (ν ^ 2),
          (Ef c s F y - Ef c s F (y + ((a + 1 : ℕ) : ℝ) * c)) ^ 2
  have hq : Continuous q := by
    have := Ef_cont c s F
    fun_prop
  have hqi : ∫⁻ y, ENNReal.ofReal (q y) ≤ ENNReal.ofReal ((ν ^ 2 * (ν ^ 2) ^ 2) * Dc) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ fun a _ => D_int c s hc hs F _)
      (Eventually.of_forall fun y => Finset.sum_nonneg fun a _ => sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_finsetSum _ fun a _ => D_int c s hc hs F _]
    refine (Finset.sum_le_card_nsmul _ _ (((ν : ℝ) ^ 2) ^ 2 * Dc) fun a ha => ?_).trans (le_of_eq ?_)
    · refine (shift_int c s hc hs F (a + 1)).trans ?_
      have : ((a + 1 : ℕ) : ℝ) ≤ ν ^ 2 := by exact_mod_cast Finset.mem_range.1 ha
      gcongr
    · simp; ring
  obtain ⟨t1, t2⟩ := tonelli (fun y => ENNReal.ofReal (q y)) (hq.measurable.ennreal_ofReal) H
  have hmk := mul_meas_ge_le_lintegral (μ := volume) t1 (ENNReal.ofReal κ)
  rw [t2] at hmk
  have hsub : {x : ℝ | ∃ p ∈ F ×ˢ F, |vl c s p - x| ≤ 2} ⊆
      {x : ℝ | M0 < ((near c s F (4 * ν ^ 2 + 10) x).image (cls k l)).card} ∪
      {x | ENNReal.ofReal κ ≤ ∫⁻ y in Set.Icc (x - H) (x + H), ENNReal.ofReal (q y)} := by
    rintro x ⟨p, hp, hpx⟩
    by_cases hx : M0 < ((near c s F (4 * ν ^ 2 + 10) x).image (cls k l)).card
    · exact Or.inl hx
    · exact Or.inr (hloc ν rfl F T0 L k l h c s hc hs hg x (not_lt.1 hx) p hp hpx)
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [ENNReal.ofReal_add (by positivity) (by positivity)]
  refine add_le_add (crowd h hM hc hs) ?_
  have hκ0 : ENNReal.ofReal κ ≠ 0 := by simpa using hκ
  rw [show 2 * H * ((ν : ℝ) ^ 2 * (ν ^ 2) ^ 2) / κ * Dc = (2 * H * (((ν : ℝ) ^ 2 * (ν ^ 2) ^ 2) * Dc)) / κ by ring,
    ENNReal.ofReal_div_of_pos hκ, ENNReal.le_div_iff_mul_le (Or.inl hκ0) (Or.inl ENNReal.ofReal_ne_top),
    mul_comm, ENNReal.ofReal_mul (by positivity)]
  exact hmk.trans (by gcongr)
