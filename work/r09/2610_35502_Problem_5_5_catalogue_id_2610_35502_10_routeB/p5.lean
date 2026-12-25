lemma G_near (c s : ℝ) (hc : |c| ≤ 1) (hs : |s| ≤ 1) (F : Finset ℕ) (H x y : ℝ)
    (hy : |y - x| ≤ H - 2) : G c s F y = ∑ p ∈ near c s F H x, P c s (y - vl c s p) := by
  unfold G near
  symm
  refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hn => P_zero c s _ hc hs ?_
  have : H < |vl c s p - x| := by
    by_contra h; exact hn (Finset.mem_filter.2 ⟨hp, not_lt.1 h⟩)
  have h2 := abs_sub_le (vl c s p) y x
  rw [abs_sub_comm (vl c s p) y] at h2
  linarith

set_option maxHeartbeats 1000000 in
lemma loc (M0 : ℕ) (hM : 1 ≤ M0) (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (ν : ℕ), ν = 7 * M0 → ∀ (F T0 L : Finset ℕ) (k l : ℕ) (_ : Blk F T0 L k l ν)
      (c s : ℝ) (_ : |c| ≤ 1) (_ : |s| ≤ 1) (_ : Gen k l ν η c s) (x : ℝ)
      (_ : ((near c s F (4 * ν ^ 2 + 10) x).image (cls k l)).card ≤ M0)
      (p0 : ℕ × ℕ) (_ : p0 ∈ F ×ˢ F) (_ : |vl c s p0 - x| ≤ 2),
      ENNReal.ofReal κ ≤ ∫⁻ y in Set.Icc (x - (4 * ν ^ 2 + 10)) (x + (4 * ν ^ 2 + 10)),
        ENNReal.ofReal (∑ a ∈ Finset.range (ν ^ 2),
          (Ef c s F y - Ef c s F (y + ((a + 1 : ℕ) : ℝ) * c)) ^ 2) := by
  set N : ℕ := 7 * M0 with hN
  have hνr : (7 : ℝ) ≤ N := by
    rw [hN]; push_cast; have : (1 : ℝ) ≤ M0 := by exact_mod_cast hM
    linarith
  set M1 : ℕ := (⌊2 * (4 * (N : ℝ) ^ 2 + 10) / η⌋₊ + 1) * M0 with hM1
  have hM1p : (1 : ℝ) ≤ M1 := by
    have : 1 ≤ M1 := Nat.mul_pos (Nat.succ_pos _) hM
    exact_mod_cast this
  set δ : ℝ := η / (2 * N ^ 2) with hδ
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by positivity)]; nlinarith
  set B : ℝ := 1 + 2 * M1 / η ^ 2 with hB
  have hBp : 0 < B := by positivity
  set δ2 : ℝ := δ / (64 * M1) with hδ2
  have hδ2p : 0 < δ2 := by positivity
  have hδ21 : δ2 ≤ 1 := by
    rw [hδ2, div_le_one (by positivity)]; linarith
  refine ⟨((δ / 8) / B ^ 2) ^ 2 * (2 * δ2), by positivity, ?_⟩
  rintro ν rfl F T0 L k l h c s hc hs hg x hx p0 hp0 hp0x
  obtain ⟨p, hp, hpx, hpT⟩ := chainL h hM rfl hη hη1 hg hc hs hδ x hx p0 hp0 hp0x
  obtain ⟨a, ha, haT⟩ := stepC h hM rfl hη hη1 hg hc hs hδ x hx _ hpx
  have hm := mult h hη hg x hx
  rw [← hM1] at hm
  have hmr : ((near c s F (4 * (N : ℝ) ^ 2 + 10) x).card : ℝ) ≤ M1 := by exact_mod_cast hm
  have hcη : η < |c| := by
    have := hg 0 0 1 0 (by simp; have := h.hk; omega) (by simp; have := h.hk; omega)
      (by rw [abs_one]; have : (1 : ℤ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
          nlinarith) (by simp) (by simp)
    simpa using this
  have hsη : η < |s| := by
    have := hg 0 0 0 1 (by simp; have := h.hk; omega) (by simp; have := h.hk; omega) (by simp)
      (by rw [abs_one]; have : (1 : ℤ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
          nlinarith) (by simp)
    simpa using this
  have hcs1 : |c * s| ≤ 1 := by rw [abs_mul]; nlinarith [abs_nonneg c, abs_nonneg s]
  have hcs2 : η ^ 2 ≤ |c * s| := by rw [abs_mul, sq]; gcongr
  have hcs0 : 0 < |c * s| := lt_of_lt_of_le (by positivity) hcs2
  set v : ℝ := ((a + 1 : ℕ) : ℝ) * c with hv
  have hva : |v| ≤ N ^ 2 := by
    have h1 : ((a + 1 : ℕ) : ℝ) ≤ N ^ 2 := by exact_mod_cast ha
    rw [hv, abs_mul, Nat.abs_cast]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _) hc).trans h1
  have Glip : ∀ y1 y2, |y1 - x| ≤ 3 * N ^ 2 + 6 → |y2 - x| ≤ 3 * N ^ 2 + 6 →
      |G c s F y1 - G c s F y2| ≤ 4 * M1 * |y1 - y2| := by
    intro y1 y2 h1 h2
    have hh := sq_nonneg (N : ℝ)
    rw [G_near c s hc hs F (4 * (N : ℝ) ^ 2 + 10) x y1 (by linarith),
      G_near c s hc hs F (4 * (N : ℝ) ^ 2 + 10) x y2 (by linarith), ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ (4 * |y1 - y2|) ?_).trans ?_)
    · intro q _
      refine (P_lip c s _ _).trans (le_of_eq ?_)
      congr 2; ring
    · rw [nsmul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_right hmr (by positivity : 0 ≤ 4 * |y1 - y2|)]
  have Gb : ∀ y1, |y1 - x| ≤ 3 * N ^ 2 + 6 → G c s F y1 / (c * s) ≤ 2 * M1 / η ^ 2 := by
    intro y1 h1
    have hh := sq_nonneg (N : ℝ)
    have h2 : |G c s F y1| ≤ 2 * M1 := by
      rw [G_near c s hc hs F (4 * (N : ℝ) ^ 2 + 10) x y1 (by linarith)]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ 2 ?_).trans ?_)
      · intro q _; exact P_bdd c s _ hc
      · rw [nsmul_eq_mul]; linarith
    refine (le_abs_self _).trans ?_
    rw [abs_div]
    gcongr
  set Δ : ℝ → ℝ := fun y => G c s F y - G c s F (y + v) with hΔ
  set w := vl c s p with hw
  have hy0 : ∃ y0, |y0 - w| ≤ δ ∧ δ / 4 ≤ |Δ y0| := by
    by_contra hh
    push Not at hh
    have h1 := hh (w + δ) (by simp [abs_of_pos hδ0])
    have h2 := hh w (by simp [hδ0.le])
    have h3 := hh (w - δ) (by simp [abs_of_pos hδ0])
    unfold T2 at hpT haT
    simp only [hΔ] at h1 h2 h3
    rw [show w + v + δ = w + δ + v by ring, show w + v - δ = w - δ + v by ring] at haT
    rw [abs_lt] at h1 h2 h3
    linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  obtain ⟨y0, hy0, hyΔ⟩ := hy0
  have hy0x : |y0 - x| ≤ 2 * N ^ 2 + 4 := by
    have := abs_sub_le y0 w x; linarith
  have hsub : Set.Icc (y0 - δ2) (y0 + δ2) ⊆
      Set.Icc (x - (4 * (N : ℝ) ^ 2 + 10)) (x + (4 * (N : ℝ) ^ 2 + 10)) := by
    have hh := sq_nonneg (N : ℝ)
    rw [abs_le] at hy0x
    refine Set.Icc_subset_Icc ?_ ?_ <;> linarith [hy0x.1, hy0x.2]
  have hlow : ∀ y ∈ Set.Icc (y0 - δ2) (y0 + δ2), ENNReal.ofReal (((δ / 8) / B ^ 2) ^ 2) ≤
      ENNReal.ofReal (∑ a ∈ Finset.range (N ^ 2),
          (Ef c s F y - Ef c s F (y + ((a + 1 : ℕ) : ℝ) * c)) ^ 2) := by
    intro y hy
    refine ENNReal.ofReal_le_ofReal ?_
    refine le_trans ?_ (Finset.single_le_sum (f := fun a : ℕ =>
      (Ef c s F y - Ef c s F (y + ((a + 1 : ℕ) : ℝ) * c)) ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_range.2 ha))
    rw [← hv]
    have hyy : |y - y0| ≤ δ2 := by rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
    have hh := sq_nonneg (N : ℝ)
    have b1 : |y - x| ≤ 2 * N ^ 2 + 5 := by have := abs_sub_le y y0 x; linarith
    have b2 : |y + v - x| ≤ 3 * N ^ 2 + 6 := by
      rw [show y + v - x = (y - x) + v by ring]; exact (abs_add_le _ _).trans (by linarith)
    have b3 : |y0 + v - x| ≤ 3 * N ^ 2 + 6 := by
      rw [show y0 + v - x = (y0 - x) + v by ring]; exact (abs_add_le _ _).trans (by linarith)
    have l1 := Glip y y0 (by linarith) (by linarith)
    have l2 := Glip (y + v) (y0 + v) b2 b3
    rw [show y + v - (y0 + v) = y - y0 by ring] at l2
    have l3 : 4 * (M1 : ℝ) * |y - y0| ≤ δ / 16 := by
      calc 4 * (M1 : ℝ) * |y - y0| ≤ 4 * M1 * δ2 := by gcongr
        _ = _ := by rw [hδ2]; field_simp; norm_num
    have l4 : δ / 8 ≤ |G c s F y - G c s F (y + v)| := by
      simp only [hΔ] at hyΔ
      have t1 := abs_sub_abs_le_abs_sub (G c s F y0 - G c s F (y0 + v)) (G c s F y - G c s F (y + v))
      have t2 : |(G c s F y0 - G c s F (y0 + v)) - (G c s F y - G c s F (y + v))| ≤ δ / 16 + δ / 16 := by
        rw [show (G c s F y0 - G c s F (y0 + v)) - (G c s F y - G c s F (y + v)) =
          (G c s F (y + v) - G c s F (y0 + v)) - (G c s F y - G c s F y0) by ring]
        exact (abs_sub _ _).trans (by linarith)
      linarith
    have g1 := G_div_nonneg c s F y
    have g2 := G_div_nonneg c s F (y + v)
    have g3 := Gb y (by linarith)
    have g4 := Gb (y + v) b2
    have g5 : δ / 8 ≤ |G c s F (y + v) / (c * s) - G c s F y / (c * s)| := by
      rw [← sub_div, abs_div, abs_sub_comm, le_div_iff₀ hcs0]
      nlinarith
    have g6 : (δ / 8) / B ^ 2 ≤ |Ef c s F y - Ef c s F (y + v)| := by
      unfold Ef
      rw [show 1 / (1 + G c s F y / (c * s)) - 1 / (1 + G c s F (y + v) / (c * s)) =
        (G c s F (y + v) / (c * s) - G c s F y / (c * s)) /
        ((1 + G c s F y / (c * s)) * (1 + G c s F (y + v) / (c * s))) by
          rw [div_sub_div _ _ (by linarith) (by linarith)]; congr 1; ring]
      rw [abs_div, abs_of_pos (a := (1 + _) * _) (by positivity), sq B]
      have u1 : 1 + G c s F y / (c * s) ≤ B := by linarith
      have u2 : 1 + G c s F (y + v) / (c * s) ≤ B := by linarith
      gcongr
    rw [← sq_abs (Ef c s F y - _)]
    gcongr
  calc ENNReal.ofReal (((δ / 8) / B ^ 2) ^ 2 * (2 * δ2))
      = ∫⁻ _ in Set.Icc (y0 - δ2) (y0 + δ2), ENNReal.ofReal (((δ / 8) / B ^ 2) ^ 2) := by
        rw [setLIntegral_const, Real.volume_Icc, ENNReal.ofReal_mul (by positivity)]
        congr 2; ring
    _ ≤ ∫⁻ y in Set.Icc (y0 - δ2) (y0 + δ2), ENNReal.ofReal (∑ a ∈ Finset.range (N ^ 2),
          (Ef c s F y - Ef c s F (y + ((a + 1 : ℕ) : ℝ) * c)) ^ 2) :=
        setLIntegral_mono' measurableSet_Icc hlow
    _ ≤ _ := lintegral_mono_set hsub
