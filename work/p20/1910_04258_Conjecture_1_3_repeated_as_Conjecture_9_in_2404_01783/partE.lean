/-! ### Part E: the power series near `t = 0` -/

lemma exp_up {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 1 + x ≤ Real.exp (x - x ^ 2 / 4) := by
  have hy : 0 ≤ x - x ^ 2 / 4 := by nlinarith
  refine le_trans ?_ (Real.quadratic_le_exp_of_nonneg hy)
  have : (1 : ℝ) / 2 ≤ (1 - x / 4) ^ 2 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg x)]

lemma exp_dn {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 1 - x ≤ Real.exp (-x - x ^ 2 / 2) := by
  rcases h1.lt_or_eq with h1 | h1
  · have h := Real.hasSum_pow_div_log_of_abs_lt_one (x := x) (by rw [abs_of_nonneg h0]; exact h1)
    have h2 := sum_le_hasSum (range 2) (fun i _ => by positivity) h
    norm_num [sum_range_succ] at h2
    rw [← Real.log_le_iff_le_exp (by linarith)]
    linarith
  · subst h1; simp only [sub_self]; exact (Real.exp_pos _).le

lemma sm (n : ℕ) (e : ℤˣ) {q : ℝ} (h0 : 0 < q) (h1 : q < 1) :
    Summable (fun k : ℕ => (val n e k : ℝ) * (-q) ^ k) := by
  have h : ‖-q‖ < 1 := by rw [norm_neg, Real.norm_of_nonneg h0.le]; exact h1
  have a := summable_pow_mul_geometric_of_norm_lt_one n h
  have b := (summable_pow_mul_geometric_of_norm_lt_one ((n + 1) / 2) h).mul_left ((e : ℤ) : ℝ)
  refine (a.add b).congr ?_
  intro k
  simp only [val]; push_cast; ring

/-- Transfer of the sign of the series to the polynomial. -/
lemma sign_transfer {n : ℕ} (hn : 1 ≤ n) (e : ℤˣ) {q : ℝ} (h0 : 0 < q) (h1 : q < 1) (σ : ℝ)
    (h : 0 < σ * ∑' k : ℕ, (val n e k : ℝ) * (-q) ^ k) : 0 < σ * (A n e).eval (-q) := by
  have h2 := eval_A hn e (sm n e h0 h1).hasSum
  have h3 : 0 < (1 - -q) ^ (n + 1) := by positivity
  have h4 := mul_pos h3 h
  nlinarith [h4, h2]

lemma val_le {n : ℕ} (hn : 50 ≤ n) (e : ℤˣ) {k : ℕ} (hk : 2 ≤ k) :
    |(val n e k : ℝ) - (k : ℝ) ^ n| ≤ 1 / 100 * (k : ℝ) ^ n := by
  have h1 : (val n e k : ℝ) - (k : ℝ) ^ n = ((e : ℤ) : ℝ) * (k : ℝ) ^ ((n + 1) / 2) := by
    simp only [val]; push_cast; ring
  have h2 : |((e : ℤ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or e with h | h <;> simp [h]
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  rw [h1, abs_mul, h2, one_mul, abs_of_nonneg (by positivity)]
  have e1 : (k : ℝ) ^ n = (k : ℝ) ^ ((n + 1) / 2) * (k : ℝ) ^ (n / 2) := by
    rw [← pow_add]; congr 1; omega
  have e2 : (100 : ℝ) ≤ (k : ℝ) ^ (n / 2) := by
    calc (100 : ℝ) ≤ 2 ^ 25 := by norm_num
      _ ≤ (k : ℝ) ^ 25 := by gcongr
      _ ≤ (k : ℝ) ^ (n / 2) := pow_le_pow_right₀ (by linarith) (by omega)
  have : (0 : ℝ) ≤ (k : ℝ) ^ ((n + 1) / 2) := by positivity
  rw [e1]
  nlinarith

lemma val_abs {n : ℕ} (hn : 50 ≤ n) (e : ℤˣ) {k : ℕ} (hk : 2 ≤ k) :
    |(val n e k : ℝ)| ≤ 101 / 100 * (k : ℝ) ^ n := by
  have h := abs_le.1 (val_le hn e hk)
  have : (0 : ℝ) ≤ (k : ℝ) ^ n := by positivity
  rw [abs_le]; constructor <;> linarith [h.1, h.2]

lemma exp_neg_one_le : Real.exp (-1) ≤ 368 / 1000 := by
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  have := Real.exp_one_gt_d9
  norm_num at this ⊢; linarith

lemma exp_neg_two_le : Real.exp (-2) ≤ 136 / 1000 := by
  have h : Real.exp (-2) = Real.exp (-1) * Real.exp (-1) := by rw [← Real.exp_add]; norm_num
  rw [h]
  have := exp_neg_one_le
  have := Real.exp_pos (-1)
  nlinarith

lemma zone1 {n j : ℕ} (hn : 50 ≤ n) (hj : 1 ≤ j) (hjn : 4 * j ^ 2 ≤ n) (e : ℤˣ) (hje : st e ≤ j) :
    0 < (-1 : ℝ) ^ j * ∑' k : ℕ, (val n e k : ℝ) * (-Real.exp (-((n : ℝ) / j))) ^ k := by
  set q := Real.exp (-((n : ℝ) / j)) with hq
  have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hjn' : 4 * (j : ℝ) ^ 2 ≤ n := by exact_mod_cast hjn
  have q0 : 0 < q := Real.exp_pos _
  have q1 : q < 1 := by rw [hq, Real.exp_lt_one_iff]; have := div_pos hn0 hj0; linarith
  set a : ℕ → ℝ := fun i => (i : ℝ) ^ n * q ^ i with ha
  have a0 : ∀ i, 0 ≤ a i := fun i => by simp only [ha]; positivity
  have hqn : q = Real.exp (-(1 / j)) ^ n := by
    rw [hq, ← Real.exp_nat_mul]; congr 1; ring
  have hx0 : (0 : ℝ) ≤ 1 / j := by positivity
  have hx1 : (1 : ℝ) / j ≤ 1 := by rw [div_le_one hj0]; exact hj1
  -- ratio upwards
  have up : ∀ i, j ≤ i → a (i + 1) ≤ 368 / 1000 * a i := by
    intro i hi
    have hi' : (j : ℝ) ≤ i := by exact_mod_cast hi
    have hi0 : (0 : ℝ) < i := lt_of_lt_of_le hj0 hi'
    have h1 : ((i : ℝ) + 1) * Real.exp (-(1 / j)) ≤ i * Real.exp (-(1 / (4 * j ^ 2))) := by
      have h2 : (i : ℝ) + 1 ≤ i * (1 + 1 / j) := by
        have : (1 : ℝ) ≤ i / j := by rw [le_div_iff₀ hj0]; linarith
        have e3 : (i : ℝ) * (1 + 1 / j) = i + i / j := by ring
        rw [e3]; linarith
      calc ((i : ℝ) + 1) * Real.exp (-(1 / j)) ≤ (i * Real.exp (1 / j - (1 / j) ^ 2 / 4)) * Real.exp (-(1 / j)) := by
            refine mul_le_mul_of_nonneg_right (h2.trans ?_) (Real.exp_pos _).le
            exact mul_le_mul_of_nonneg_left (exp_up hx0 hx1) hi0.le
        _ = i * Real.exp (-(1 / (4 * j ^ 2))) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; field_simp; ring
    have h3 : Real.exp (-(1 / (4 * (j : ℝ) ^ 2))) ^ n ≤ 368 / 1000 := by
      refine le_trans ?_ exp_neg_one_le
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      have : (1 : ℝ) ≤ n * (1 / (4 * (j : ℝ) ^ 2)) := by
        rw [mul_one_div, le_div_iff₀ (by positivity)]; linarith
      linarith
    have h4 := pow_le_pow_left₀ (by positivity) h1 n
    rw [mul_pow, mul_pow, ← hqn] at h4
    simp only [ha]
    push_cast
    calc ((i : ℝ) + 1) ^ n * q ^ (i + 1) = (((i : ℝ) + 1) ^ n * q) * q ^ i := by ring
      _ ≤ ((i : ℝ) ^ n * Real.exp (-(1 / (4 * (j : ℝ) ^ 2))) ^ n) * q ^ i := by gcongr
      _ ≤ ((i : ℝ) ^ n * (368 / 1000)) * q ^ i := by gcongr
      _ = 368 / 1000 * ((i : ℝ) ^ n * q ^ i) := by ring
  -- ratio downwards
  have dn : ∀ i, i + 1 ≤ j → a i ≤ 136 / 1000 * a (i + 1) := by
    intro i hi
    have hi' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hi
    have hi0 : (0 : ℝ) ≤ i := by positivity
    have h1 : (i : ℝ) ≤ ((i + 1) * Real.exp (-(1 / (2 * j ^ 2)))) * Real.exp (-(1 / j)) := by
      have h2 : (i : ℝ) ≤ (i + 1) * (1 - 1 / j) := by
        have : ((i : ℝ) + 1) / j ≤ 1 := by rw [div_le_one hj0]; linarith
        have e3 : ((i : ℝ) + 1) * (1 - 1 / j) = i + 1 - (i + 1) / j := by ring
        rw [e3]; linarith
      calc (i : ℝ) ≤ (i + 1) * Real.exp (-(1 / j) - (1 / j) ^ 2 / 2) := by
            refine h2.trans ?_
            exact mul_le_mul_of_nonneg_left (exp_dn hx0 hx1) (by linarith)
        _ = _ := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; field_simp; ring
    have h3 : Real.exp (-(1 / (2 * (j : ℝ) ^ 2))) ^ n ≤ 136 / 1000 := by
      refine le_trans ?_ exp_neg_two_le
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      have : (2 : ℝ) ≤ n * (1 / (2 * (j : ℝ) ^ 2)) := by
        rw [mul_one_div, le_div_iff₀ (by positivity)]; linarith
      linarith
    have h4 := pow_le_pow_left₀ hi0 h1 n
    rw [mul_pow, mul_pow, ← hqn] at h4
    simp only [ha]
    push_cast
    calc (i : ℝ) ^ n * q ^ i ≤ (((i : ℝ) + 1) ^ n * Real.exp (-(1 / (2 * (j : ℝ) ^ 2))) ^ n * q) * q ^ i := by gcongr
      _ ≤ (((i : ℝ) + 1) ^ n * (136 / 1000) * q) * q ^ i := by gcongr
      _ = 136 / 1000 * (((i : ℝ) + 1) ^ n * q ^ (i + 1)) := by ring
  have haj : 0 < a j := by simp only [ha]; positivity
  set b : ℕ → ℝ := fun k => (val n e k : ℝ) * (-q) ^ k with hb
  have habs : ∀ k, |b k| = |(val n e k : ℝ)| * q ^ k := by
    intro k; simp only [hb]; rw [abs_mul, abs_pow, abs_neg, abs_of_pos q0]
  have b2 : ∀ k, 2 ≤ k → |b k| ≤ 101 / 100 * a k := by
    intro k hk
    rw [habs]
    have := mul_le_mul_of_nonneg_right (val_abs hn e hk) (pow_pos q0 k).le
    simp only [ha]; linarith
  have b0 : b 0 = 0 := by
    have h0 : n ≠ 0 := by omega
    have h0' : (n + 1) / 2 ≠ 0 := by omega
    simp [hb, val, h0, h0']
  have b1 : |b 1| ≤ 2 * a 1 := by
    rw [habs]; simp only [ha, val]
    rcases Int.units_eq_one_or e with h | h <;> simp [h] <;> nlinarith
  -- lower part
  have low : |∑ k ∈ range j, b k| ≤ 35 / 100 * a j := by
    have key : ∀ m, 2 ≤ m → m ≤ j → |∑ k ∈ range m, b k| ≤ 35 / 100 * a m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base =>
        intro h
        rw [sum_range_succ, sum_range_one, b0, zero_add]
        have := dn 1 (by omega)
        have := a0 2
        norm_num at *; linarith
      | succ m hm ih =>
        intro h
        rw [sum_range_succ]
        have h1 := ih (by omega)
        have h2 := b2 m hm
        have h3 := dn m h
        have h4 := a0 (m + 1)
        refine (abs_add_le _ _).trans ?_
        linarith
    rcases Nat.lt_or_ge j 2 with h | h
    · have : j = 1 := by omega
      rw [this, sum_range_one, b0, abs_zero]
      have := a0 1; positivity
    · exact key j h le_rfl
  -- upper part
  have geo : ∀ s, a (j + 1 + s) ≤ 368 / 1000 * a j * (368 / 1000) ^ s := by
    intro s
    induction s with
    | zero => simpa using up j le_rfl
    | succ s ih =>
      have := up (j + 1 + s) (by omega)
      rw [pow_succ]
      have e1 : j + 1 + (s + 1) = j + 1 + s + 1 := by ring
      rw [e1]; linarith
  have hsum : Summable b := sm n e q0 q1
  have hi : |∑' s, b (s + (j + 1))| ≤ 60 / 100 * a j := by
    have hg : HasSum (fun s : ℕ => 101 / 100 * (368 / 1000 * a j) * (368 / 1000 : ℝ) ^ s)
        (101 / 100 * (368 / 1000 * a j) * (1 - 368 / 1000)⁻¹) :=
      (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have := tsum_of_norm_bounded hg (f := fun s => b (s + (j + 1))) (by
      intro s
      rw [Real.norm_eq_abs, add_comm s]
      refine (b2 _ (by omega)).trans ?_
      have := geo s; linarith)
    rw [Real.norm_eq_abs] at this
    refine this.trans ?_
    norm_num; linarith
  have main : 98 / 100 * a j ≤ (-1 : ℝ) ^ j * b j := by
    have e1 : (-1 : ℝ) ^ j * b j = (val n e j : ℝ) * q ^ j := by
      simp only [hb]; rw [neg_pow q j]
      have : (-1 : ℝ) ^ j * (-1) ^ j = 1 := by rw [← mul_pow]; norm_num
      calc _ = ((-1 : ℝ) ^ j * (-1) ^ j) * ((val n e j : ℝ) * q ^ j) := by ring
        _ = _ := by rw [this, one_mul]
    rw [e1]
    have hv : 98 / 100 * (j : ℝ) ^ n ≤ (val n e j : ℝ) := by
      rcases Nat.lt_or_ge j 2 with h | h
      · have hj1 : j = 1 := by omega
        rcases st_cases e with h' | h'
        · subst hj1; simp [val, h'.1]; norm_num
        · omega
      · have := (abs_le.1 (val_le hn e h)).1
        have : (0 : ℝ) ≤ (j : ℝ) ^ n := by positivity
        linarith
    have := mul_le_mul_of_nonneg_right hv (pow_pos q0 j).le
    simp only [ha]; linarith
  rw [← hsum.sum_add_tsum_nat_add (j + 1), sum_range_succ]
  have s1 : ∀ x : ℝ, -|x| ≤ (-1 : ℝ) ^ j * x := by
    intro x
    have : |(-1 : ℝ) ^ j * x| = |x| := by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [← this]; exact neg_abs_le _
  have t1 := s1 (∑ k ∈ range j, b k)
  have t2 := s1 (∑' s, b (s + (j + 1)))
  have : (-1 : ℝ) ^ j * (∑ k ∈ range j, b k + b j + ∑' s, b (s + (j + 1))) =
    (-1 : ℝ) ^ j * (∑ k ∈ range j, b k) + (-1 : ℝ) ^ j * b j +
      (-1 : ℝ) ^ j * (∑' s, b (s + (j + 1))) := by ring
  rw [this]; linarith

/-! ### Part F: the expansion over the poles -/

lemma hasSum_tel : HasSum (fun n : ℕ => (1 : ℝ) / ((n + 1) * (n + 2))) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun i => by positivity)]
  have h : ∀ N : ℕ, ∑ n ∈ range N, (1 : ℝ) / ((n + 1) * (n + 2)) = 1 - 1 / ((N : ℝ) + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => rw [sum_range_succ, ih]; push_cast; field_simp; ring
  simp_rw [h]
  simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1

open Complex in
/-- Lipschitz summation at `z = 1/2 + i u / (2 π)`. -/
lemma lipschitz {k : ℕ} (hk : 1 ≤ k) {u : ℝ} (hu : 0 < u) :
    ∑' m : ℤ, 1 / ((u : ℂ) - I * Real.pi * (2 * m + 1)) ^ (k + 1) =
      ((1 / (k.factorial : ℝ) * ∑' i : ℕ, (i : ℝ) ^ k * (-Real.exp (-u)) ^ i : ℝ) : ℂ) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  let z : UpperHalfPlane := ⟨1 / 2 + I * (u / (2 * Real.pi) : ℝ), by
    have : 0 < u / (2 * Real.pi) := by positivity
    simpa using this⟩
  have hz : (z : ℂ) = 1 / 2 + I * (u / (2 * Real.pi) : ℝ) := rfl
  have h := EisensteinSeries.qExpansion_identity hk z
  have e1 : cexp (2 * Real.pi * I * z) = ((-Real.exp (-u) : ℝ) : ℂ) := by
    have : (2 * Real.pi * I * z : ℂ) = Real.pi * I + ((-u : ℝ) : ℂ) := by
      rw [hz]; push_cast; field_simp; ring_nf; simp; ring
    rw [this, Complex.exp_add, Complex.exp_pi_mul_I]; push_cast; ring
  rw [e1] at h
  have hc : (-2 * Real.pi * I : ℂ) ^ (k + 1) ≠ 0 :=
    pow_ne_zero _ (by simp [hpi])
  have e2 : ∀ m : ℤ, 1 / ((u : ℂ) - I * Real.pi * (2 * m + 1)) ^ (k + 1) =
      ((-2 * Real.pi * I : ℂ) ^ (k + 1))⁻¹ * (1 / ((z : ℂ) + m) ^ (k + 1)) := by
    intro m
    have : (u : ℂ) - I * Real.pi * (2 * m + 1) = (-2 * Real.pi * I) * (z + m) := by
      rw [hz]; push_cast; field_simp; ring_nf; simp; ring
    rw [this, mul_pow, one_div, mul_inv, one_div]
  simp_rw [e2]
  rw [tsum_mul_left, h]
  push_cast
  field_simp

open Complex in
/-- The normalized series is a cosine up to a small error. -/
lemma pole_bound {k : ℕ} (hk : 1 ≤ k) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2) :
    |(Real.pi / Real.sin θ) ^ (k + 1) * (1 / (k.factorial : ℝ) *
      ∑' i : ℕ, (i : ℝ) ^ k * (-Real.exp (-(Real.pi / Real.tan θ))) ^ i)
      - 2 * Real.cos ((k + 1) * θ)| ≤ 1 / (Real.sin θ ^ 2 * (k + 1)) := by
  have hpi := Real.pi_pos
  have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hcs : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have ht : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two h0 h1
  set u := Real.pi / Real.tan θ with hu
  have hu0 : 0 < u := div_pos hpi ht
  set r := Real.pi / Real.sin θ with hr
  have hr0 : 0 < r := div_pos hpi hs
  have hur : u = r * Real.cos θ := by rw [hu, hr, Real.tan_eq_sin_div_cos]; field_simp
  have hpr : Real.pi = r * Real.sin θ := by rw [hr]; field_simp
  set f : ℤ → ℂ := fun m => (r : ℂ) ^ (k + 1) * (1 / ((u : ℂ) - I * Real.pi * (2 * m + 1)) ^ (k + 1)) with hf
  set s2 := Real.sin θ ^ 2 with hs2
  have hs20 : 0 < s2 := by positivity
  -- bound for the far poles
  have far : ∀ (m : ℤ) (n : ℕ), (2 * (m : ℝ) + 1) ^ 2 = (2 * n + 3) ^ 2 →
      ‖f m‖ ≤ 1 / (2 * s2 * (k + 1)) * (1 / (((n : ℝ) + 1) * (n + 2))) := by
    intro m n hmn
    set w : ℂ := (u : ℂ) - I * Real.pi * (2 * m + 1) with hw
    set x := 4 * ((n : ℝ) + 1) * (n + 2) * s2 with hx
    have hx0 : 0 < x := by positivity
    have hnw : ‖w‖ ^ 2 = r ^ 2 * (1 + x) := by
      have hre : w.re = u := by simp [hw]
      have him : w.im = -(Real.pi * (2 * m + 1)) := by simp [hw]
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
      have hcs2 : Real.cos θ ^ 2 = 1 - s2 := by rw [hs2]; linarith [Real.sin_sq_add_cos_sq θ]
      calc u * u + -(Real.pi * (2 * m + 1)) * -(Real.pi * (2 * m + 1))
          = u ^ 2 + Real.pi ^ 2 * (2 * (m : ℝ) + 1) ^ 2 := by ring
        _ = (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 * (2 * n + 3) ^ 2 := by rw [hmn, ← hur, ← hpr]
        _ = r ^ 2 * (Real.cos θ ^ 2 + s2 * (2 * n + 3) ^ 2) := by rw [hs2]; ring
        _ = _ := by rw [hcs2, hx]; ring
    have hw' : ‖w‖ = r * (1 + x) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (norm_nonneg w), hnw, Real.sqrt_mul (sq_nonneg r),
        Real.sqrt_sq hr0.le]
    have hbern : 1 + ((k : ℝ) + 1) / 2 * x ≤ ((1 + x) ^ (1 / 2 : ℝ)) ^ (k + 1) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      have := one_add_mul_self_le_rpow_one_add (s := x) (by linarith) (p := ((k : ℝ) + 1) / 2) (by
        have : (1 : ℝ) ≤ k := by exact_mod_cast hk
        linarith)
      refine this.trans (le_of_eq ?_)
      congr 1; push_cast; ring
    have e1 : ‖f m‖ = 1 / ((1 + x) ^ (1 / 2 : ℝ)) ^ (k + 1) := by
      simp only [hf]
      rw [norm_mul, norm_div, norm_pow, norm_pow, norm_one, Complex.norm_real,
        Real.norm_of_nonneg hr0.le, ← hw, hw', mul_pow]
      have : 0 < ((1 + x) ^ (1 / 2 : ℝ)) ^ (k + 1) := by positivity
      field_simp
    rw [e1, ← one_div_mul_one_div_rev, one_div_mul_one_div_rev, one_div_mul_one_div_rev]
    refine one_div_le_one_div_of_le (by positivity) (le_trans (le_of_eq ?_) (le_trans ?_ hbern))
    · exact (((k : ℝ) + 1) / 2 * x)
    · rw [hx]; ring
    · linarith
  -- the two near poles
  have near : f 0 + f (-1) = ((2 * Real.cos ((k + 1) * θ) : ℝ) : ℂ) := by
    have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    have a1 : (u : ℂ) - I * Real.pi * (2 * (0 : ℤ) + 1) = r * cexp (-(θ * I)) := by
      rw [← neg_mul, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
      rw [hur]; nth_rewrite 1 [hpr]; push_cast; ring
    have a2 : (u : ℂ) - I * Real.pi * (2 * (-1 : ℤ) + 1) = r * cexp (θ * I) := by
      rw [Complex.exp_mul_I]
      rw [hur]; nth_rewrite 1 [hpr]; push_cast; ring
    simp only [hf]
    rw [a1, a2, mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
    have b1 : (r : ℂ) ^ (k + 1) ≠ 0 := pow_ne_zero _ hrc
    have c1 : ∀ y : ℂ, (r : ℂ) ^ (k + 1) * (1 / ((r : ℂ) ^ (k + 1) * cexp y)) = cexp (-y) := by
      intro y; rw [Complex.exp_neg]; field_simp
    rw [c1, c1]
    push_cast
    rw [Complex.two_cos]
    rw [show -(((k : ℂ) + 1) * -(θ * I)) = ((k : ℂ) + 1) * θ * I by ring,
      show -(((k : ℂ) + 1) * (θ * I)) = -(((k : ℂ) + 1) * θ) * I by ring]
  set B := 1 / (2 * s2 * ((k : ℝ) + 1)) with hB
  have hBs := hasSum_tel.mul_left B
  have f1 : ∀ n : ℕ, ‖f ((n + 1 : ℕ) : ℤ)‖ ≤ B * (1 / (((n : ℝ) + 1) * (n + 2))) := by
    intro n; refine far _ n ?_; push_cast; ring
  have f2 : ∀ n : ℕ, ‖f (-(((n + 1 : ℕ) : ℤ) + 1))‖ ≤ B * (1 / (((n : ℝ) + 1) * (n + 2))) := by
    intro n; refine far _ n ?_; push_cast; ring
  have s1 : Summable (fun n : ℕ => f ((n + 1 : ℕ) : ℤ)) := Summable.of_norm_bounded hBs.summable f1
  have s2' : Summable (fun n : ℕ => f (-(((n + 1 : ℕ) : ℤ) + 1))) :=
    Summable.of_norm_bounded hBs.summable f2
  have t1 := (hasSum_nat_add_iff (f := fun n : ℕ => f (n : ℤ)) 1).1 s1.hasSum
  have t2 := (hasSum_nat_add_iff (f := fun n : ℕ => f (-((n : ℤ) + 1))) 1).1 s2'.hasSum
  have t3 := (HasSum.of_nat_of_neg_add_one t1 t2).tsum_eq
  have g1 := tsum_of_norm_bounded hBs f1
  have g2 := tsum_of_norm_bounded hBs f2
  have hL : ∑' m : ℤ, f m = (((Real.pi / Real.sin θ) ^ (k + 1) * (1 / (k.factorial : ℝ) *
      ∑' i : ℕ, (i : ℝ) ^ k * (-Real.exp (-u)) ^ i) : ℝ) : ℂ) := by
    simp only [hf]; rw [tsum_mul_left, lipschitz hk hu0, ← hr]; push_cast; ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, ← hL, t3, ← near]
  simp only [sum_range_one, Nat.cast_zero, zero_add]
  have e3 : ∀ x y : ℂ, x + f 0 + (y + f (-1)) - (f 0 + f (-1)) = x + y := by intro x y; ring
  rw [e3]
  refine (norm_add_le _ _).trans ((add_le_add g1 g2).trans (le_of_eq ?_))
  rw [hB]; field_simp; ring

