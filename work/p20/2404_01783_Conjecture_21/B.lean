
/-! ### Generating function -/

lemma summable_aux (n : ℕ) (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    Summable fun j : ℕ => ((j : ℝ) + 1) ^ n * (-x) ^ j := by
  have h := summable_pow_mul_geometric_of_norm_lt_one n (r := -x)
    (by rw [norm_neg, Real.norm_eq_abs, abs_of_pos h0]; exact h1)
  have h2 := ((summable_nat_add_iff 1).2 h).mul_left (-x)⁻¹
  refine h2.congr fun j => ?_
  have : (-x) ≠ 0 := by linarith
  push_cast
  rw [pow_succ]; field_simp

/-- Multiplying a power series by `1 - X` multiplies its value by `1 - t`. -/
lemma tsum_one_sub_mul (F : PowerSeries ℝ) (t v : ℝ)
    (h : HasSum (fun j => PowerSeries.coeff j F * t ^ j) v) :
    HasSum (fun j => PowerSeries.coeff j ((1 - PowerSeries.X) * F) * t ^ j) ((1 - t) * v) := by
  have h2 : HasSum (fun j => PowerSeries.coeff j (PowerSeries.X * F) * t ^ j) (t * v) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, PowerSeries.coeff_zero_X_mul, zero_mul, sub_zero,
      PowerSeries.coeff_succ_X_mul]
    refine (h.mul_left t).congr_fun ?_
    intro j; rw [pow_succ]; ring
  have := h.sub h2
  rw [show (1 - t) * v = v - t * v by ring]
  refine this.congr_fun fun j => ?_
  rw [sub_mul, one_mul, map_sub, sub_mul]

noncomputable def W (n : ℕ) : PowerSeries ℝ := PowerSeries.mk fun j => ((j : ℝ) + 1) ^ n

lemma W_succ (n : ℕ) : W (n + 1) = W n + PowerSeries.X * PowerSeries.derivative (R := ℝ) (W n) := by
  ext j
  rcases j with _ | j
  · simp [W]
  · rw [map_add, PowerSeries.coeff_succ_X_mul]
    simp [W, PowerSeries.coeff_derivative]; ring

lemma W_eq (n : ℕ) : (1 - PowerSeries.X) ^ (n + 1) * W n = (A n : PowerSeries ℝ) := by
  induction n with
  | zero =>
    rw [A_zero]
    have : W 0 = PowerSeries.mk 1 := by ext; simp [W]
    rw [this, zero_add, pow_one, mul_comm, PowerSeries.mk_one_mul_one_sub_eq_one]; simp
  | succ n ih =>
    have hd : PowerSeries.derivative (R := ℝ) (A n : PowerSeries ℝ)
        = (derivative (A n) : ℝ[X]) := PowerSeries.derivative_coe _
    have hcast : (((n : ℝ[X])) : PowerSeries ℝ) = (n : PowerSeries ℝ) :=
      map_natCast (Polynomial.coeToPowerSeries.ringHom (R := ℝ)) n
    rw [A_succ]
    push_cast
    rw [hcast]
    rw [← hd, ← ih, W_succ, Derivation.leibniz, Derivation.leibniz_pow]
    simp only [map_sub, PowerSeries.derivative_X, smul_eq_mul, nsmul_eq_mul,
      Nat.add_sub_cancel, Derivation.map_one_eq_zero]
    push_cast
    ring

lemma A_gf (n : ℕ) (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    (A n).eval (-x) = (1 + x) ^ (n + 1) * ∑' j : ℕ, ((j : ℝ) + 1) ^ n * (-x) ^ j := by
  have key : ∀ m : ℕ, HasSum (fun j => PowerSeries.coeff j ((1 - PowerSeries.X) ^ m * W n) * (-x) ^ j)
      ((1 + x) ^ m * ∑' j : ℕ, ((j : ℝ) + 1) ^ n * (-x) ^ j) := by
    intro m
    induction m with
    | zero => simpa [W] using (summable_aux n x h0 h1).hasSum
    | succ m ih =>
      have := tsum_one_sub_mul _ _ _ ih
      rw [pow_succ', mul_assoc, pow_succ', mul_assoc]
      simpa using this
  have h := key (n + 1)
  rw [W_eq] at h
  have h2 : HasSum (fun j => PowerSeries.coeff j (A n : PowerSeries ℝ) * (-x) ^ j)
      ((A n).eval (-x)) := by
    rw [eval_eq_sum_range]
    simp only [Polynomial.coeff_coe]
    refine hasSum_sum_of_ne_finset_zero fun j hj => ?_
    rw [coeff_eq_zero_of_natDegree_lt (by simpa using hj), zero_mul]
  exact h2.unique h

/-! ### Test points near zero: one term of the series dominates -/

lemma dominant (n k : ℕ) (hk : 2 ≤ k) (u v x r : ℝ) (hu : u = (((k : ℝ) - 1) / k) ^ n)
    (hv : v = (((k : ℝ) + 1) / k) ^ n) (hx0 : 0 < x) (hx1 : x < 1) (hr : r ≤ 1 / 4)
    (h1 : r * x = u) (h2 : v * x = r) :
    1 < (-1) ^ (k - 1) * ∑' j : ℕ, ((j : ℝ) + 1) ^ n * (-x) ^ j := by
  have hk0 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hu0 : 0 < u := by rw [hu]; apply pow_pos; apply div_pos <;> linarith
  have hr0 : 0 < r := by
    by_contra h; push Not at h
    have := mul_nonpos_of_nonpos_of_nonneg h hx0.le; linarith
  set M : ℝ := (k : ℝ) ^ n * x ^ (k - 1) with hM
  have hM0 : 0 < M := by positivity
  -- terms before the peak
  have before : ∀ i, i ≤ k - 1 → ((k : ℝ) - i) ^ n * x ^ (k - 1 - i) ≤ M * r ^ i := by
    intro i hi
    have hik : (i : ℝ) ≤ k - 1 := by
      have : i + 1 ≤ k := by omega
      have : (i : ℝ) + 1 ≤ k := by exact_mod_cast this
      linarith
    have b : ((k : ℝ) - i) / k ≤ (((k : ℝ) - 1) / k) ^ i := by
      have := one_add_mul_le_pow (a := -(1 / (k : ℝ))) (by
        have : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        linarith) i
      calc ((k : ℝ) - i) / k = 1 + i * -(1 / (k : ℝ)) := by field_simp; ring
        _ ≤ _ := this
        _ = _ := by congr 1; field_simp; ring
    have b2 : (((k : ℝ) - i) / k) ^ n ≤ u ^ i := by
      rw [hu, ← pow_mul, mul_comm n i, pow_mul]
      exact pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) b n
    have e : x ^ (k - 1) = x ^ (k - 1 - i) * x ^ i := by rw [← pow_add]; congr 1; omega
    calc ((k : ℝ) - i) ^ n * x ^ (k - 1 - i)
        = (k : ℝ) ^ n * (((k : ℝ) - i) / k) ^ n * x ^ (k - 1 - i) := by
          rw [← mul_pow]; congr 2; field_simp
      _ ≤ (k : ℝ) ^ n * u ^ i * x ^ (k - 1 - i) := by gcongr
      _ = M * r ^ i := by rw [← h1, hM, e, mul_pow]; ring
  have after : ∀ i : ℕ, ((k : ℝ) + i) ^ n * x ^ (k - 1 + i) ≤ M * r ^ i := by
    intro i
    have b : ((k : ℝ) + i) / k ≤ (((k : ℝ) + 1) / k) ^ i := by
      have := one_add_mul_le_pow (a := (1 / (k : ℝ))) (by
        have : 0 ≤ 1 / (k : ℝ) := by positivity
        linarith) i
      calc ((k : ℝ) + i) / k = 1 + i * (1 / (k : ℝ)) := by field_simp
        _ ≤ _ := this
        _ = _ := by congr 1; field_simp
    have b2 : (((k : ℝ) + i) / k) ^ n ≤ v ^ i := by
      rw [hv, ← pow_mul, mul_comm n i, pow_mul]
      exact pow_le_pow_left₀ (by positivity) b n
    calc ((k : ℝ) + i) ^ n * x ^ (k - 1 + i)
        = (k : ℝ) ^ n * (((k : ℝ) + i) / k) ^ n * x ^ (k - 1 + i) := by
          rw [← mul_pow]; congr 2; field_simp
      _ ≤ (k : ℝ) ^ n * v ^ i * x ^ (k - 1 + i) := by gcongr
      _ = M * r ^ i := by rw [← h2, hM, pow_add, mul_pow]; ring
  have hM4 : 4 ≤ M := by
    have h := before (k - 1) le_rfl
    have e : ((k : ℝ) - ((k - 1 : ℕ) : ℝ)) = 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [e] at h
    simp only [one_pow, Nat.sub_self, pow_zero, mul_one] at h
    have h3 : r ^ (k - 1) ≤ r := by
      calc r ^ (k - 1) ≤ r ^ 1 := pow_le_pow_of_le_one hr0.le (by linarith) (by omega)
        _ = r := pow_one r
    have h4 : M * r ^ (k - 1) ≤ M * (1 / 4) := by gcongr; exact h3.trans hr
    linarith
  set f : ℕ → ℝ := fun j => ((j : ℝ) + 1) ^ n * (-x) ^ j with hf
  have hsum : Summable f := summable_aux n x hx0 hx1
  have hs := hsum.sum_add_tsum_nat_add k
  have hgeo : HasSum (fun i : ℕ => M * r ^ (i + 1)) (M * (r / (1 - r))) := by
    have := (hasSum_geometric_of_lt_one hr0.le (by linarith : r < 1)).mul_left (M * r)
    rw [show M * (r / (1 - r)) = M * r * (1 - r)⁻¹ by rw [div_eq_mul_inv]; ring]
    refine this.congr_fun fun i => ?_
    rw [pow_succ]; ring
  have habs : ∀ j, |f j| = ((j : ℝ) + 1) ^ n * x ^ j := by
    intro j
    simp only [hf]
    rw [abs_mul, abs_pow, abs_pow, abs_neg, abs_of_pos hx0, abs_of_nonneg (by positivity)]
  have tail : |∑' i, f (i + k)| ≤ M * (r / (1 - r)) := by
    rw [← Real.norm_eq_abs]
    refine tsum_of_norm_bounded hgeo fun i => ?_
    rw [Real.norm_eq_abs, habs]
    have := after (i + 1)
    have e : k - 1 + (i + 1) = i + k := by omega
    rw [e] at this
    refine le_trans (le_of_eq ?_) this
    push_cast; ring
  obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at *
  have head : |∑ j ∈ Finset.range l, f j| ≤ M * (r / (1 - r)) := by
    rw [← Finset.sum_range_reflect]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_trans (Finset.sum_le_sum (g := fun i => M * r ^ (i + 1)) fun i hi => ?_)
      (sum_le_hasSum _ (fun i _ => by positivity) hgeo)
    have hi := Finset.mem_range.1 hi
    rw [habs]
    have := before (i + 1) (by omega)
    have e : l - 1 - i = l - (i + 1) := by omega
    rw [e]
    refine le_trans (le_of_eq ?_) this
    congr 2
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have peak : (-1) ^ l * f l = M := by
    simp only [hf, hM]
    rw [neg_pow x]
    have : ((-1 : ℝ) ^ l) * (-1) ^ l = 1 := by rw [← mul_pow]; simp
    push_cast
    linear_combination ((l : ℝ) + 1) ^ n * x ^ l * this
  have hq : r / (1 - r) ≤ 1 / 3 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hq2 : M * (r / (1 - r)) ≤ M * (1 / 3) := by gcongr
  rw [← hs, Finset.sum_range_succ, mul_add, mul_add, peak]
  have s1 : |(-1 : ℝ) ^ l * ∑ j ∈ Finset.range l, f j| ≤ M * (1 / 3) := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact head.trans hq2
  have s2 : |(-1 : ℝ) ^ l * ∑' i, f (i + (l + 1))| ≤ M * (1 / 3) := by
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact tail.trans hq2
  have := neg_abs_le ((-1 : ℝ) ^ l * ∑ j ∈ Finset.range l, f j)
  have := neg_abs_le ((-1 : ℝ) ^ l * ∑' i, f (i + (l + 1)))
  linarith

/-- Test point for small `k`. -/
noncomputable def xd (n k : ℕ) : ℝ := Real.sqrt ((((k : ℝ) - 1) / (k + 1)) ^ n)

lemma direct (n k : ℕ) (hn : 45 ≤ n) (hk : 2 ≤ k) (h4 : 4 * k ^ 2 ≤ n + 1) :
    0 < xd n k ∧ xd n k < 1 ∧
      1 < (-1) ^ (k - 1) * ∑' j : ℕ, ((j : ℝ) + 1) ^ n * (-xd n k) ^ j := by
  have hk0 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hu0 : 0 < (((k : ℝ) - 1) / k) ^ n := by apply pow_pos; apply div_pos <;> linarith
  have hv0 : 0 < (((k : ℝ) + 1) / k) ^ n := by positivity
  have hw : 0 < ((k : ℝ) - 1) / (k + 1) := by apply div_pos <;> linarith
  have hx0 : 0 < xd n k := Real.sqrt_pos.2 (pow_pos hw n)
  have hx1 : xd n k < 1 := by
    rw [xd, Real.sqrt_lt' one_pos, one_pow]
    apply pow_lt_one₀ hw.le _ (by omega)
    rw [div_lt_one (by linarith)]; linarith
  have hsq : xd n k ^ 2 = (((k : ℝ) - 1) / (k + 1)) ^ n := Real.sq_sqrt (pow_pos hw n).le
  have huv : (((k : ℝ) + 1) / k) ^ n * xd n k ^ 2 = (((k : ℝ) - 1) / k) ^ n := by
    rw [hsq, ← mul_pow]; congr 1; field_simp
  refine ⟨hx0, hx1, ?_⟩
  refine dominant n k hk _ _ (xd n k) ((((k : ℝ) + 1) / k) ^ n * xd n k) rfl rfl hx0 hx1 ?_ ?_ rfl
  · refine abs_le_of_sq_le_sq' ?_ (by norm_num) |>.2
    have e : ((((k : ℝ) + 1) / k) ^ n * xd n k) ^ 2 = (1 - 1 / (k : ℝ) ^ 2) ^ n := by
      rw [mul_pow, sq (((((k : ℝ) + 1) / k)) ^ n), mul_assoc, huv, ← mul_pow]
      congr 1; field_simp; ring
    rw [e]
    have hkk : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
    have h5 : 1 - 1 / (k : ℝ) ^ 2 ≤ Real.exp (-(1 / (k : ℝ) ^ 2)) := by
      have := Real.add_one_le_exp (-(1 / (k : ℝ) ^ 2)); linarith
    have h6 : (0 : ℝ) ≤ 1 - 1 / (k : ℝ) ^ 2 := by
      rw [sub_nonneg, div_le_one hkk]; nlinarith
    have h7 : (3 : ℝ) ≤ n * (1 / (k : ℝ) ^ 2) := by
      rw [mul_one_div, le_div_iff₀ hkk]
      have a1 : 4 * (k : ℝ) ^ 2 ≤ n + 1 := by exact_mod_cast h4
      have a2 : (45 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have h8 : (16 : ℝ) ≤ Real.exp 3 := by
      have : (2.7 : ℝ) ≤ Real.exp 1 := by have := Real.exp_one_gt_d9; linarith
      calc (16 : ℝ) ≤ 2.7 ^ 3 := by norm_num
        _ ≤ Real.exp 1 ^ 3 := by gcongr
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    calc (1 - 1 / (k : ℝ) ^ 2) ^ n ≤ Real.exp (-(1 / (k : ℝ) ^ 2)) ^ n := by gcongr
      _ = Real.exp (-(n * (1 / (k : ℝ) ^ 2))) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-3) := Real.exp_le_exp.2 (by linarith)
      _ = (Real.exp 3)⁻¹ := Real.exp_neg 3
      _ ≤ 16⁻¹ := by gcongr
      _ = (1 / 4) ^ 2 := by norm_num
  · rw [mul_assoc, ← sq, huv]
