lemma Ef_pos (c s : ℝ) (F : Finset ℕ) (y : ℝ) : 0 < Ef c s F y := by
  have := G_div_nonneg c s F y; unfold Ef; positivity

lemma Ef_le (c s : ℝ) (F : Finset ℕ) (y : ℝ) : Ef c s F y ≤ 1 := by
  have := G_div_nonneg c s F y
  unfold Ef; rw [div_le_one (by positivity)]; linarith

lemma Ef_cont (c s : ℝ) (F : Finset ℕ) : Continuous (Ef c s F) := by
  unfold Ef
  refine Continuous.div continuous_const ?_ fun y => ?_
  · exact continuous_const.add ((G_cont c s F).div_const _)
  · have := G_div_nonneg c s F y; show 1 + G c s F y / (c * s) ≠ 0; positivity

lemma Ef_supp (c s : ℝ) (hc : |c| ≤ 1) (hs : |s| ≤ 1) (F : Finset ℕ) :
    ∃ T : ℝ, ∀ y, T < |y| → Ef c s F y = 1 := by
  refine ⟨2 + ∑ p ∈ F ×ˢ F, |c * p.1 + s * p.2|, fun y hy => ?_⟩
  have : G c s F y = 0 := by
    unfold G
    refine Finset.sum_eq_zero fun p hp => P_zero c s _ hc hs ?_
    have h1 := Finset.single_le_sum (f := fun p : ℕ × ℕ => |c * p.1 + s * p.2|)
      (fun _ _ => abs_nonneg _) hp
    have h2 := abs_sub_abs_le_abs_sub y (c * p.1 + s * p.2)
    linarith [h1]
  simp [Ef, this]

lemma cpt_int (f : ℝ → ℝ) (hf : Continuous f) (T : ℝ) (h : ∀ y, T < |y| → f y = 0) :
    Integrable f := by
  refine hf.integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (isCompact_Icc (a := -T) (b := T)) fun y hy => h y ?_
  by_contra hh
  exact hy (Set.mem_Icc.2 (abs_le.1 (not_lt.1 hh)))

lemma Ef_int (c s : ℝ) (hc : |c| ≤ 1) (hs : |s| ≤ 1) (F : Finset ℕ) :
    Integrable (fun y => 1 - Ef c s F y ^ 2) := by
  obtain ⟨T, hT⟩ := Ef_supp c s hc hs F
  have := Ef_cont c s F
  exact cpt_int _ (by fun_prop) T fun y hy => by simp [hT y hy]

lemma D_int (c s : ℝ) (hc : |c| ≤ 1) (hs : |s| ≤ 1) (F : Finset ℕ) (v : ℝ) :
    Integrable (fun y => (Ef c s F y - Ef c s F (y + v)) ^ 2) := by
  obtain ⟨T, hT⟩ := Ef_supp c s hc hs F
  have := Ef_cont c s F
  refine cpt_int _ (by fun_prop) (T + |v|) fun y hy => ?_
  have h2 := abs_sub_abs_le_abs_sub y (-v)
  rw [abs_neg, sub_neg_eq_add] at h2
  rw [hT y (by linarith [abs_nonneg v]), hT (y + v) (by linarith)]; simp

lemma conv (ι : Type*) (I : Finset ι) (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i) (w : ℝ) (hw : 0 ≤ w)
    (h : ∑ i ∈ I, u i = I.card * w) : I.card * (1 / (1 + w)) ≤ ∑ i ∈ I, 1 / (1 + u i) := by
  have h1 : ∀ i ∈ I, 1 / (1 + w) - (u i - w) / (1 + w) ^ 2 ≤ 1 / (1 + u i) := by
    intro i _
    have := hu i
    rw [← sub_nonneg, show 1 / (1 + u i) - (1 / (1 + w) - (u i - w) / (1 + w) ^ 2)
      = (u i - w) ^ 2 / ((1 + u i) * (1 + w) ^ 2) by field_simp; ring]
    positivity
  have h2 := Finset.sum_le_sum h1
  rw [Finset.sum_sub_distrib, ← Finset.sum_div (f := fun i => u i - w), Finset.sum_sub_distrib, h] at h2
  simpa using h2

lemma var_low (k : ℕ) (e : ℕ → ℝ) (m : ℝ) :
    ∑ a ∈ Finset.range (k - 1), (e (a + 1) - e a) ^ 2 ≤ 4 * ∑ a ∈ Finset.range k, (e a - m) ^ 2 := by
  rcases k with _ | k
  · simp
  simp only [Nat.add_sub_cancel]
  have h1 : ∑ a ∈ Finset.range k, (e (a + 1) - e a) ^ 2 ≤
      ∑ a ∈ Finset.range k, (2 * (e (a + 1) - m) ^ 2 + 2 * (e a - m) ^ 2) :=
    Finset.sum_le_sum fun a _ => by nlinarith [sq_nonneg (e (a + 1) - m + (e a - m))]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
  have h2 := Finset.sum_range_succ (fun a => (e a - m) ^ 2) k
  have h3 := Finset.sum_range_succ' (fun a => (e a - m) ^ 2) k
  nlinarith [sq_nonneg (e k - m), sq_nonneg (e 0 - m)]

lemma point (K : ℕ → ℕ) (hK : ∀ j, 2 ≤ K j) (n : ℕ) (c s y : ℝ) :
    ∑ b ∈ Finset.range (K n), ∑ a ∈ Finset.range (K n - 1),
      (Ef c s (S K (n + 1)) (y - (c * (a + 1 : ℕ) + s * b))
        - Ef c s (S K (n + 1)) (y - (c * a + s * b))) ^ 2 ≤
    4 * (∑ q ∈ Finset.range (K n) ×ˢ Finset.range (K n),
      Ef c s (S K (n + 1)) (y - (c * q.1 + s * q.2)) ^ 2
      - K n ^ 2 * Ef c s (S K n) (y / K n ^ 2) ^ 2) := by
  have hk : (0 : ℝ) < K n := by exact_mod_cast (by linarith [hK n] : 0 < K n)
  set I := Finset.range (K n) ×ˢ Finset.range (K n) with hI
  have hc : (I.card : ℝ) = (K n : ℝ) ^ 2 := by simp [hI, sq]
  set e : ℕ × ℕ → ℝ := fun q => Ef c s (S K (n + 1)) (y - (c * q.1 + s * q.2)) with he
  have h1 : (K n : ℝ) ^ 2 * Ef c s (S K n) (y / K n ^ 2) ≤ ∑ q ∈ I, e q := by
    have := conv _ I (fun q => G c s (S K (n + 1)) (y - (c * q.1 + s * q.2)) / (c * s))
      (fun q => G_div_nonneg _ _ _ _) (G c s (S K n) (y / K n ^ 2) / (c * s)) (G_div_nonneg _ _ _ _)
      (by rw [← Finset.sum_div, G_split K hK, hc, mul_div_assoc])
    rw [hc] at this
    exact this
  set m := (∑ q ∈ I, e q) / (K n : ℝ) ^ 2 with hm
  have hm' : ∑ q ∈ I, e q = (K n : ℝ) ^ 2 * m := by rw [hm]; field_simp
  have h0 := Ef_pos c s (S K n) (y / K n ^ 2)
  have h2 : Ef c s (S K n) (y / K n ^ 2) ≤ m := by
    rw [hm']at h1; exact le_of_mul_le_mul_left h1 (by positivity)
  have h3 : ∑ q ∈ I, (e q - m) ^ 2 = ∑ q ∈ I, e q ^ 2 - (K n : ℝ) ^ 2 * m ^ 2 := by
    have : ∀ q ∈ I, (e q - m) ^ 2 = e q ^ 2 - 2 * m * e q + m ^ 2 := fun q _ => by ring
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hm', Finset.sum_const, nsmul_eq_mul, hc]; ring
  have h4 : ∑ q ∈ I, (e q - m) ^ 2 = ∑ b ∈ Finset.range (K n), ∑ a ∈ Finset.range (K n),
      (e (a, b) - m) ^ 2 := by
    rw [hI, Finset.sum_product, Finset.sum_comm]
  have h5 : ∑ b ∈ Finset.range (K n), ∑ a ∈ Finset.range (K n - 1),
      (e (a + 1, b) - e (a, b)) ^ 2 ≤ 4 * ∑ q ∈ I, (e q - m) ^ 2 := by
    rw [h4, Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ => var_low (K n) (fun a => e (a, b)) m
  have h6 : Ef c s (S K n) (y / K n ^ 2) ^ 2 ≤ m ^ 2 := by gcongr
  refine h5.trans ?_
  rw [h3]
  have : (K n : ℝ) ^ 2 * Ef c s (S K n) (y / K n ^ 2) ^ 2 ≤ (K n : ℝ) ^ 2 * m ^ 2 := by gcongr
  linarith

/-- one step of the energy decrement -/
lemma energy (K : ℕ → ℕ) (hK : ∀ j, 2 ≤ K j) (n : ℕ) (c s : ℝ) (hc : |c| ≤ 1) (hs : |s| ≤ 1) :
    ∫ y, (Ef c s (S K (n + 1)) y - Ef c s (S K (n + 1)) (y + c)) ^ 2 ≤
    8 * (K n ^ 2 * (∫ y, (1 - Ef c s (S K n) y ^ 2)) - ∫ y, (1 - Ef c s (S K (n + 1)) y ^ 2)) := by
  have hk2 : (2 : ℝ) ≤ K n := by exact_mod_cast hK n
  have hk1 : 1 ≤ K n := by linarith [hK n]
  set k := K n with hkd
  set E := Ef c s (S K (n + 1)) with hE
  set D := ∫ y, (E y - E (y + c)) ^ 2 with hD
  have hD0 : 0 ≤ D := integral_nonneg fun y => sq_nonneg _
  have iE : ∀ v, Integrable (fun y => 1 - E (y - v) ^ 2) := fun v =>
    (Ef_int c s hc hs (S K (n + 1))).comp_sub_right v
  have iD : ∀ v, Integrable (fun y => (E (y - v) - E (y - v + c)) ^ 2) := fun v =>
    (D_int c s hc hs (S K (n + 1)) c).comp_sub_right v
  have i0 : Integrable (fun y => 1 - Ef c s (S K n) (y / k ^ 2) ^ 2) :=
    (Ef_int c s hc hs (S K n)).comp_div (by positivity)
  have key : ∫ y, ∑ b ∈ Finset.range k, ∑ a ∈ Finset.range (k - 1),
      (E (y - (c * (a + 1 : ℕ) + s * b)) - E (y - (c * (a + 1 : ℕ) + s * b) + c)) ^ 2 ≤
      ∫ y, 4 * ((k : ℝ) ^ 2 * (1 - Ef c s (S K n) (y / k ^ 2) ^ 2)
        - ∑ q ∈ Finset.range k ×ˢ Finset.range k, (1 - E (y - (c * q.1 + s * q.2)) ^ 2)) := by
    refine integral_mono (integrable_finsetSum _ fun b _ => integrable_finsetSum _ fun a _ =>
      iD _) (((i0.const_mul _).sub (integrable_finsetSum _ fun q _ => iE _)).const_mul _) ?_
    intro y
    have := point K hK n c s y
    simp only
    rw [Finset.sum_sub_distrib]
    have e2 : ∀ (a b : ℕ), y - (c * (a + 1 : ℕ) + s * b) + c = y - (c * a + s * b) := by
      intro a b; push_cast; ring
    simp_rw [e2]
    refine this.trans (le_of_eq ?_)
    simp; ring
  rw [integral_finsetSum _ fun b _ => integrable_finsetSum _ fun a _ => iD _] at key
  have e1 : ∀ b ∈ Finset.range k, ∫ y, ∑ a ∈ Finset.range (k - 1),
      (E (y - (c * (a + 1 : ℕ) + s * b)) - E (y - (c * (a + 1 : ℕ) + s * b) + c)) ^ 2
      = (k - 1 : ℕ) * D := by
    intro b _
    rw [integral_finsetSum _ fun a _ => iD _]
    rw [Finset.sum_congr rfl fun a _ =>
      integral_sub_right_eq_self (fun y => (E y - E (y + c)) ^ 2) (c * (a + 1 : ℕ) + s * b)]
    simp [hD]
  rw [Finset.sum_congr rfl e1, integral_const_mul, integral_sub (i0.const_mul _)
    (integrable_finsetSum _ fun q _ => iE _), integral_finsetSum _ fun q _ => iE _,
    integral_const_mul] at key
  have e3 : ∀ q ∈ Finset.range k ×ˢ Finset.range k,
      ∫ y, (1 - E (y - (c * (q.1 : ℕ) + s * (q.2 : ℕ))) ^ 2) = ∫ y, (1 - E y ^ 2) := fun q _ =>
    integral_sub_right_eq_self (fun y => 1 - E y ^ 2) (c * (q.1 : ℕ) + s * (q.2 : ℕ))
  rw [Finset.sum_congr rfl e3] at key
  rw [Measure.integral_comp_div (fun y => 1 - Ef c s (S K n) y ^ 2) ((k : ℝ) ^ 2)] at key
  simp only [Finset.sum_const, Finset.card_range, Finset.card_product, nsmul_eq_mul,
    smul_eq_mul] at key
  rw [abs_of_nonneg (by positivity), Nat.cast_sub hk1] at key
  push_cast at key
  set X := ∫ y, (1 - Ef c s (S K n) y ^ 2)
  set Y := ∫ y, (1 - E y ^ 2)
  have h7 : (k : ℝ) * (k / 2 * D) ≤ k * ((k - 1) * D) := by gcongr; linarith
  have h8 : (k : ℝ) ^ 2 * D ≤ (k : ℝ) ^ 2 * (8 * (k ^ 2 * X - Y)) := by nlinarith
  have h9 : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
  have h10 : D ≤ 8 * (k ^ 2 * X - Y) := le_of_mul_le_mul_left h8 h9
  exact h10
