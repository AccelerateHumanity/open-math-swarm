
/-! ### Windows -/

/-- `log (maxocc w)`. -/
noncomputable def Φ (w : List Bool) : ℝ := Real.log (maxocc w)

lemma Φ_nonneg (w : List Bool) : 0 ≤ Φ w :=
  Real.log_nonneg (by exact_mod_cast one_le_maxocc w)

lemma Φ_append (w w' : List Bool) : Φ w + Φ w' ≤ Φ (w ++ w') := by
  have h1 : (0 : ℝ) < maxocc w := by exact_mod_cast one_le_maxocc w
  have h2 : (0 : ℝ) < maxocc w' := by exact_mod_cast one_le_maxocc w'
  unfold Φ
  rw [← Real.log_mul h1.ne' h2.ne']
  exact Real.log_le_log (by positivity) (by exact_mod_cast maxocc_append w w')

lemma Φ_take (w : List Bool) (j : ℕ) : Φ (w.take j) ≤ Φ w := by
  have := Φ_append (w.take j) (w.drop j)
  rw [List.take_append_drop] at this
  linarith [Φ_nonneg (w.drop j)]

lemma windows (w : List Bool) (K N : ℕ) :
    ∑ j ∈ range N, Φ ((w.drop j).take K) ≤ K * Φ w := by
  have h1 : ∀ j, Φ ((w.drop j).take K) ≤ Φ (w.take (j + K)) - Φ (w.take j) := by
    intro j
    have := Φ_append (w.take j) ((w.drop j).take K)
    rw [← List.take_add] at this
    linarith
  have h2 := Finset.sum_range_add (fun j => Φ (w.take j)) N K
  have h3 := Finset.sum_range_add (fun j => Φ (w.take j)) K N
  rw [add_comm K N, h2] at h3
  have h4 : ∑ j ∈ range K, Φ (w.take (N + j)) ≤ K * Φ w := by
    refine (Finset.sum_le_sum fun j _ => Φ_take w (N + j)).trans ?_
    simp
  have h5 : 0 ≤ ∑ j ∈ range K, Φ (w.take j) := Finset.sum_nonneg fun j _ => Φ_nonneg _
  have h6 := Finset.sum_le_sum fun j (_ : j ∈ range N) => h1 j
  rw [Finset.sum_sub_distrib] at h6
  simp only [add_comm K] at h3
  linarith

lemma sp_window (w : List Bool) (j K x : ℕ) (hx : x < K) :
    sp ((w.drop j).take K) x = sp w (j + x) := by
  rw [sp_eq_get, sp_eq_get, List.getElem?_take_of_lt hx, List.getElem?_drop]

lemma shift_sum (f : ℕ → ℝ) (hf : ∀ i, |f i| ≤ 1) (n N x : ℕ) (h : x + N ≤ n) :
    |∑ j ∈ range N, f (x + j)| ≤ |∑ i ∈ range n, f i| + (n - N : ℕ) := by
  obtain ⟨d, rfl⟩ : ∃ d, n = x + N + d := ⟨n - (x + N), by omega⟩
  have e : ∑ i ∈ range (x + N + d), f i = ∑ i ∈ range x, f i + ∑ j ∈ range N, f (x + j)
      + ∑ j ∈ range d, f (x + N + j) := by
    rw [Finset.sum_range_add, Finset.sum_range_add]
  have b : ∀ (g : ℕ → ℝ) (k : ℕ), (∀ i, |g i| ≤ 1) → |∑ i ∈ range k, g i| ≤ k := by
    intro g k hg
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hg i).trans ?_)
    simp
  have b1 := b f x hf
  have b2 := b (fun j => f (x + N + j)) d (fun i => hf _)
  have : ((x + N + d - N : ℕ) : ℝ) = x + d := by
    rw [show x + N + d - N = x + d by omega]; push_cast; ring
  rw [this]
  have h3 : ∑ j ∈ range N, f (x + j) = ∑ i ∈ range (x + N + d), f i - ∑ i ∈ range x, f i
      - ∑ j ∈ range d, f (x + N + j) := by rw [e]; ring
  rw [h3]
  refine (abs_sub _ _).trans ?_
  have := abs_sub (∑ i ∈ range (x + N + d), f i) (∑ i ∈ range x, f i)
  linarith

lemma pair_window (w : List Bool) (K N : ℕ) (hN : N + K = w.length + 1) (D : ℝ)
    (hD : ∀ x, x + 1 < K → |cor w (x + 1)| ≤ D) (x y : ℕ) (hxy : x < y) (hy : y < K) :
    |∑ j ∈ range N, sp w (j + x) * sp w (j + y)| ≤ D + K := by
  obtain ⟨t, rfl⟩ : ∃ t, y = x + (t + 1) := ⟨y - x - 1, by omega⟩
  have h := shift_sum (fun i => sp w i * sp w (i + (t + 1))) (fun i => by
    rw [abs_mul]; exact mul_le_one₀ (sp_abs _ _) (abs_nonneg _) (sp_abs _ _))
    w.length N x (by omega)
  have h1 := hD t (by omega)
  have h2 : ((w.length - N : ℕ) : ℝ) ≤ K := by exact_mod_cast (by omega : w.length - N ≤ K)
  have h3 : ∑ j ∈ range N, sp w (j + x) * sp w (j + (x + (t + 1)))
      = ∑ j ∈ range N, sp w (x + j) * sp w (x + j + (t + 1)) :=
    Finset.sum_congr rfl fun j _ => by
      rw [add_comm j x, show j + (x + (t + 1)) = x + j + (t + 1) by omega]
  rw [h3]
  unfold cor at h1
  linarith

lemma block_energy (w : List Bool) (K N : ℕ) (hN : N + K = w.length + 1) (D : ℝ) (hD0 : 0 ≤ D)
    (hD : ∀ x, x + 1 < K → |cor w (x + 1)| ≤ D) :
    (N * ∑ x ∈ range K, ∑ i ∈ range K, β x i ^ 2 - K ^ 3 * (D + K)) / 9
      ≤ ∑ j ∈ range N, ∑ i ∈ range K, (∑ x ∈ range K, β x i / 3 * sp w (j + x)) ^ 2 := by
  have e1 : ∑ j ∈ range N, ∑ i ∈ range K, (∑ x ∈ range K, β x i / 3 * sp w (j + x)) ^ 2
      = ∑ i ∈ range K, ∑ x ∈ range K, ∑ y ∈ range K,
          β x i * β y i / 9 * ∑ j ∈ range N, sp w (j + x) * sp w (j + y) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [sq, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∀ i ∈ range K, ∀ x ∈ range K, ∀ y ∈ range K,
      (if x = y then N * β x i ^ 2 / 9 else 0) - (D + K) / 9
        ≤ β x i * β y i / 9 * ∑ j ∈ range N, sp w (j + x) * sp w (j + y) := by
    intro i _ x hx y hy
    have hx := Finset.mem_range.mp hx
    have hy := Finset.mem_range.mp hy
    split_ifs with hxy
    · subst hxy
      have : ∑ j ∈ range N, sp w (j + x) * sp w (j + x) = N := by
        rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ))
          (fun j hj => sp_sq (by have := Finset.mem_range.mp hj; omega))]
        simp
      rw [this]
      have : (0 : ℝ) ≤ K := by positivity
      nlinarith
    · have hP : |∑ j ∈ range N, sp w (j + x) * sp w (j + y)| ≤ D + K := by
        rcases Nat.lt_or_gt_of_ne hxy with h | h
        · exact pair_window w K N hN D hD x y h hy
        · have := pair_window w K N hN D hD y x h hx
          simpa only [mul_comm] using this
      have h1 : 0 ≤ β x i * β y i := mul_nonneg (β_nonneg _ _) (β_nonneg _ _)
      have h2 : β x i * β y i ≤ 1 := mul_le_one₀ (β_le_one _ _) (β_nonneg _ _) (β_le_one _ _)
      have h3 := (abs_le.mp hP).1
      have h4 : (0 : ℝ) ≤ D + K := by positivity
      nlinarith
  rw [e1]
  refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun x hx =>
    Finset.sum_le_sum fun y hy => e2 i hi x hx y hy)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have e3 : ∑ i ∈ range K, ∑ x ∈ range K, ∑ y ∈ range K,
      (if x = y then N * β x i ^ 2 / 9 else 0)
      = N / 9 * ∑ x ∈ range K, ∑ i ∈ range K, β x i ^ 2 := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_ite_eq, if_pos hx]; ring
  rw [e3]; ring

/-- Case B, assembled: all short correlations are small. -/
lemma caseB_total (w : List Bool) (K N : ℕ) (hN : N + K = w.length + 1)
    (hg : 18 * (Real.log (K + 1) + 1) ≤ ∑ x ∈ range K, ∑ i ∈ range K, β x i ^ 2)
    (D : ℝ) (hD0 : 0 ≤ D) (hD : ∀ x, x + 1 < K → |cor w (x + 1)| ≤ D) :
    N * (K * Real.log (3 / 2) + 1) - K ^ 3 * (D + K) / 18 ≤ K * Φ w := by
  refine le_trans ?_ (windows w K N)
  have h1 : ∀ j ∈ range N, K * Real.log (3 / 2) - Real.log (K + 1)
      + (∑ i ∈ range K, (∑ x ∈ range K, β x i / 3 * sp w (j + x)) ^ 2) / 2
      ≤ Φ ((w.drop j).take K) := by
    intro j hj
    have hj := Finset.mem_range.mp hj
    have := caseB ((w.drop j).take K) K (by
      rw [List.length_take, List.length_drop]; omega)
    refine le_trans (le_of_eq ?_) this
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    exact Finset.sum_congr rfl fun x hx => by rw [sp_window _ _ _ _ (Finset.mem_range.mp hx)]
  refine le_trans ?_ (Finset.sum_le_sum h1)
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h2 := block_energy w K N hN D hD0 hD
  have h3 : (0 : ℝ) ≤ N := by positivity
  have h4 := mul_le_mul_of_nonneg_left hg h3
  linarith

/-! ### The uniform exponential gain -/

lemma cor_abs (w : List Bool) (t : ℕ) : |cor w t| ≤ w.length := by
  unfold cor
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => (1 : ℝ))
    fun i _ => ?_).trans (by simp))
  rw [abs_mul]; exact mul_le_one₀ (sp_abs _ _) (abs_nonneg _) (sp_abs _ _)

lemma cor_big (w : List Bool) (t : ℕ) (h : w.length ≤ t) : cor w t = 0 :=
  Finset.sum_eq_zero fun y _ => by rw [sp_big (i := y + t) (by omega), mul_zero]

lemma gain : ∃ γ > 0, ∃ A : ℝ, ∀ w : List Bool, 0 < w.length →
    w.length * (Real.log (3 / 2) + γ) - Real.log (w.length + 1) - A ≤ Φ w := by
  obtain ⟨K, hK, hg⟩ := growth
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  obtain ⟨δ, hδ, hinv⟩ := compact_inv K (1 / K ^ 3) (by positivity)
  have hL : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  set γ : ℝ := min (δ ^ 2 / 162) (1 / (2 * (K : ℝ))) with hγ
  have hγ1 : γ ≤ δ ^ 2 / 162 := min_le_left _ _
  have hγ2 : γ ≤ 1 / (2 * K) := min_le_right _ _
  have hγ0 : 0 < γ := lt_min (by positivity) (by positivity)
  set A : ℝ := K * (Real.log (3 / 2) + 1) + K ^ 3 with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨γ, hγ0, A, fun w hw => ?_⟩
  have hn : (0 : ℝ) < w.length := by exact_mod_cast hw
  have hlog : 0 ≤ Real.log (w.length + 1) := Real.log_nonneg (by linarith)
  by_cases hc : ∃ x < K, 1 / (K : ℝ) ^ 3 ≤ |cor w (x + 1) / w.length|
  · -- a non-negligible correlation
    obtain ⟨r, hr⟩ := hinv (fun x => cor w (x + 1) / w.length) (fun x => by
      rw [abs_div, abs_of_pos hn, div_le_one hn]; exact cor_abs _ _) hc
    have ht : ∑' x, β x r * (cor w (x + 1) / w.length) = 9 * E w (T r) / w.length := by
      rw [tsum_eq_sum (s := range w.length) (fun x hx => by
        rw [cor_big w (x + 1) (by simp at hx; omega)]; simp), mean_T w r w.length le_rfl,
        Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [ht, abs_div, abs_of_pos hn, le_div_iff₀ hn, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 9)]
      at hr
    have key : w.length * Real.log (3 / 2) - Real.log (w.length + 1) + w.length * (δ ^ 2 / 162)
        ≤ Φ w := by
      rcases le_total 0 (E w (T r)) with hs | hs
      · rw [abs_of_nonneg hs] at hr
        have := caseA w r (δ / 9)
        unfold Φ
        nlinarith
      · rw [abs_of_nonpos hs] at hr
        have := caseA w r (-(δ / 9))
        unfold Φ
        nlinarith
    have := mul_le_mul_of_nonneg_left hγ1 hn.le
    linarith
  · -- all short correlations are small
    push Not at hc
    rcases Nat.lt_or_ge w.length K with hsm | hbig
    · have h1 : (w.length : ℝ) ≤ K := by exact_mod_cast hsm.le
      have h2 : γ ≤ 1 := hγ2.trans (by rw [div_le_one (by positivity)]; linarith)
      have h3 : w.length * (Real.log (3 / 2) + γ) ≤ K * (Real.log (3 / 2) + 1) :=
        mul_le_mul h1 (by linarith) (by positivity) (by positivity)
      have : (0 : ℝ) ≤ K ^ 3 := by positivity
      linarith [Φ_nonneg w]
    · obtain ⟨N, hN⟩ : ∃ N, N + K = w.length + 1 := ⟨w.length + 1 - K, by omega⟩
      have hNr : (N : ℝ) = w.length + 1 - K := by
        have : (N : ℝ) + K = w.length + 1 := by exact_mod_cast hN
        linarith
      have hb := caseB_total w K N hN hg (w.length / K ^ 3) (by positivity) (fun x hx => by
        have := (hc x (by omega)).le
        rw [abs_div, abs_of_pos hn, div_le_iff₀ hn] at this
        refine this.trans (le_of_eq (by ring)))
      rw [hNr] at hb
      have e : (K : ℝ) ^ 3 * (w.length / K ^ 3 + K) = w.length + K ^ 4 := by
        field_simp
      rw [e] at hb
      have h5 : (K : ℝ) * (w.length * (Real.log (3 / 2) + γ) - A) ≤ K * Φ w := by
        have h6 : (K : ℝ) * γ ≤ 1 / 2 := by
          calc (K : ℝ) * γ ≤ K * (1 / (2 * K)) := mul_le_mul_of_nonneg_left hγ2 (by linarith)
            _ = 1 / 2 := by field_simp
        have h7 := mul_le_mul_of_nonneg_left h6 hn.le
        have h8 : (K : ℝ) * A = K * (K * Real.log (3 / 2)) + K * K + K ^ 4 := by rw [hA]; ring
        have h9 : 0 ≤ (K : ℝ) * Real.log (3 / 2) := by positivity
        have h10 : (K : ℝ) ≤ K * K := by nlinarith
        have h11 : (0 : ℝ) ≤ K ^ 4 := by positivity
        nlinarith
      have := le_of_mul_le_mul_left h5 (by linarith)
      linarith

/-! ### The limit -/

lemma minEntropy_le (w : List Bool) : minEntropy w.length ≤ subwordEntropy w := by
  have h := ciInf_le (Set.finite_range (fun v : Fin w.length → Bool =>
    subwordEntropy (List.ofFn v))).bddBelow w.get
  simpa [minEntropy] using h

lemma exists_minEntropy (n : ℕ) : ∃ w : List Bool, w.length = n ∧ subwordEntropy w = minEntropy n := by
  obtain ⟨v, hv⟩ := exists_eq_ciInf_of_finite (f := fun v : Fin n → Bool =>
    subwordEntropy (List.ofFn v))
  exact ⟨List.ofFn v, by simp, hv⟩

lemma entropy_eq (w : List Bool) : subwordEntropy w = Φ w / Real.log 2 := rfl

lemma minEntropy_super (m n : ℕ) : minEntropy m + minEntropy n ≤ minEntropy (m + n) := by
  obtain ⟨w, hw, he⟩ := exists_minEntropy (m + n)
  have h1 := minEntropy_le (w.take m)
  have h2 := minEntropy_le (w.drop m)
  rw [List.length_take, hw, min_eq_left (by omega)] at h1
  rw [List.length_drop, hw, Nat.add_sub_cancel_left] at h2
  have h3 := Φ_append (w.take m) (w.drop m)
  rw [List.take_append_drop] at h3
  have h4 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [← he]
  refine (add_le_add h1 h2).trans ?_
  rw [entropy_eq, entropy_eq, entropy_eq, ← add_div]
  gcongr

lemma minEntropy_upper (n : ℕ) : minEntropy n ≤ n := by
  obtain ⟨w, hw, he⟩ := exists_minEntropy n
  have h4 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [← he, entropy_eq, div_le_iff₀ h4, ← hw, ← Real.log_pow]
  exact Real.log_le_log (by exact_mod_cast one_le_maxocc w) (by exact_mod_cast maxocc_le w)

/-- Conjecture 5.2 holds. -/
theorem solution : Statement := by
  have hsub : Subadditive (fun n => -minEntropy n) := by
    intro m n
    have := minEntropy_super m n
    linarith
  have hlim := hsub.tendsto_lim ⟨-1, by
    rintro _ ⟨n, rfl⟩
    have h := minEntropy_upper n
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0; simp
    · have : (0 : ℝ) < n := by exact_mod_cast h0
      simp only
      rw [le_div_iff₀ this]; linarith⟩
  have hlim2 : Tendsto (fun n : ℕ => minEntropy n / n) atTop (𝓝 (-hsub.lim)) := by
    refine hlim.neg.congr fun n => ?_
    ring
  refine ⟨_, hlim2, ?_⟩
  obtain ⟨γ, hγ, A, hA⟩ := gain
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlow : Tendsto (fun n : ℕ => ((Real.log (3 / 2) + γ)
      - Real.log ((n : ℝ) + 1) / n - A / n) / Real.log 2) atTop
      (𝓝 (((Real.log (3 / 2) + γ) - 0 - 0) / Real.log 2)) := by
    refine Tendsto.div_const (Tendsto.sub (Tendsto.sub tendsto_const_nhds ?_) ?_) _
    · have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).comp
        (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
      have h' : Tendsto (fun n : ℕ => ((n : ℝ) + 1) / n) atTop (𝓝 (1 + 0)) := by
        refine (tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat).congr' ?_
        filter_upwards [eventually_gt_atTop 0] with n hn
        have : (0 : ℝ) < n := by exact_mod_cast hn
        field_simp
      have h3 := h.mul h'
      rw [zero_mul] at h3
      refine h3.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have : (0 : ℝ) < n := by exact_mod_cast hn
      have h1 : (0 : ℝ) < n + 1 := by linarith
      simp only [Function.comp, id]
      field_simp
    · exact tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hge := le_of_tendsto_of_tendsto hlow hlim2 (by
    filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨w, hw, he⟩ := exists_minEntropy n
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    have := hA w (by omega)
    rw [hw] at this
    rw [← he, entropy_eq, div_right_comm]
    refine div_le_div_of_nonneg_right ?_ h2.le
    rw [le_div_iff₀ hnr]
    refine le_trans (le_of_eq ?_) this
    field_simp)
  refine lt_of_lt_of_le ?_ hge
  rw [Real.logb]
  refine div_lt_div_of_pos_right ?_ h2
  linarith

end Swarm
