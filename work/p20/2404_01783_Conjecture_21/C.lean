
/-! ### Test points in the centre: Lipschitz's formula -/

lemma hasSum_tele (c : ℝ) (hc : 0 ≤ c) :
    HasSum (fun j : ℕ => c / (((j : ℝ) + 1) * (j + 2))) c := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun j => by positivity)]
  have h : ∀ N : ℕ, ∑ j ∈ Finset.range N, c / (((j : ℝ) + 1) * (j + 2)) = c - c * (1 / ((N : ℝ) + 1)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; field_simp; ring
  simp_rw [h]
  have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul c
  simpa using this.const_sub c

/-- The normalised lattice points `2 sin θ (z + d)`. -/
noncomputable def w (θ : ℝ) (d : ℤ) : ℂ := (Real.sin θ * (1 + 2 * d) : ℝ) + (Real.cos θ : ℝ) * Complex.I

lemma w_norm_sq (θ : ℝ) (d : ℤ) : ‖w θ d‖ ^ 2 = 1 + 4 * (d * (d + 1)) * Real.sin θ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, w, Complex.normSq_add_mul_I]
  have := Real.sin_sq_add_cos_sq θ
  linear_combination this

lemma w_bound (θ : ℝ) (hθ : 0 < Real.sin θ) (p : ℕ) (hp : 2 ≤ p) (d : ℤ) (j : ℕ)
    (hd : (d : ℝ) * (d + 1) = ((j : ℝ) + 1) * (j + 2)) :
    ‖1 / w θ d ^ p‖ ≤ (1 / (2 * p * Real.sin θ ^ 2)) / (((j : ℝ) + 1) * (j + 2)) := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 := w_norm_sq θ d
  rw [hd] at h1
  set s : ℝ := 4 * (((j : ℝ) + 1) * (j + 2)) * Real.sin θ ^ 2 with hs
  have hs0 : 0 < s := by positivity
  have h2 : 1 + (p / 2 : ℝ) * s ≤ ‖w θ d‖ ^ p := by
    have := one_add_mul_self_le_rpow_one_add (s := s) (by linarith) (p := (p / 2 : ℝ)) (by linarith)
    refine this.trans (le_of_eq ?_)
    rw [← h1, ← Real.rpow_natCast (‖w θ d‖) 2, ← Real.rpow_mul (norm_nonneg _),
      ← Real.rpow_natCast]
    congr 1; push_cast; ring
  rw [norm_div, norm_one, norm_pow, div_div]
  apply one_div_le_one_div_of_le (by positivity)
  refine le_trans (le_of_eq ?_) ((le_add_of_nonneg_left zero_le_one).trans h2)
  rw [hs]; ring

set_option maxHeartbeats 1000000 in
lemma lipschitz (n : ℕ) (hn : 1 ≤ n) (θ : ℝ) (h0 : 0 < θ) (h1 : θ < Real.pi / 2) :
    ∃ T : ℝ, |T| ≤ 1 / ((n + 1 : ℕ) * Real.sin θ ^ 2) ∧
      (∑' m : ℕ, (m : ℝ) ^ n * (-Real.exp (-(Real.pi * Real.cos θ / Real.sin θ))) ^ m)
        * Real.pi ^ (n + 1)
      = n.factorial * Real.sin θ ^ (n + 1) * (2 * Real.cos ((n + 1 : ℕ) * θ) + T) := by
  have hS : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith [Real.pi_pos])
  have hC : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], h1⟩
  have hπ := Real.pi_pos
  set S := Real.sin θ with hSd
  set p := n + 1 with hp
  let z : UpperHalfPlane := ⟨((1 / 2 : ℝ) : ℂ) + ((Real.cos θ / (2 * S) : ℝ) : ℂ) * Complex.I, by
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      Complex.I_re]
    have : 0 < Real.cos θ / (2 * S) := by positivity
    linarith⟩
  have hz : (z : ℂ) = ((1 / 2 : ℝ) : ℂ) + ((Real.cos θ / (2 * S) : ℝ) : ℂ) * Complex.I := rfl
  have hSc : (S : ℂ) ≠ 0 := by exact_mod_cast hS.ne'
  have hid := EisensteinSeries.qExpansion_identity hn z
  have hq : Complex.exp (2 * Real.pi * Complex.I * z)
      = ((-Real.exp (-(Real.pi * Real.cos θ / S)) : ℝ) : ℂ) := by
    have : 2 * (Real.pi : ℂ) * Complex.I * z
        = Real.pi * Complex.I + ((-(Real.pi * Real.cos θ / S) : ℝ) : ℂ) := by
      rw [hz]; push_cast; field_simp
      linear_combination Complex.cos θ * Complex.I_sq
    rw [this, Complex.exp_add, Complex.exp_pi_mul_I, ← Complex.ofReal_exp]; push_cast; ring
  rw [hq] at hid
  have hw : ∀ d : ℤ, 1 / ((z : ℂ) + d) ^ p = (2 * S) ^ p * (1 / w θ d ^ p) := by
    intro d
    have : w θ d = 2 * S * ((z : ℂ) + d) := by
      rw [hz, w]; push_cast; field_simp; rw [hSd]; push_cast; ring
    rw [this, mul_pow (2 * (S : ℂ))]
    have h3 : (2 * (S : ℂ)) ^ p ≠ 0 := pow_ne_zero _ (by simpa using hSc)
    field_simp
  simp only [← hp] at hid
  simp_rw [hw] at hid
  rw [tsum_mul_left] at hid
  -- split the lattice sum
  have hp2 : 2 ≤ p := by omega
  have hp0 : (0 : ℝ) < p := by positivity
  set c : ℝ := 1 / (2 * p * S ^ 2) with hc
  have hc0 : 0 ≤ c := by positivity
  have b1 : ∀ j : ℕ, ‖1 / w θ ((j + 1 : ℕ) : ℤ) ^ p‖ ≤ c / (((j : ℝ) + 1) * (j + 2)) := fun j =>
    w_bound θ hS p hp2 _ j (by push_cast; ring)
  have b2 : ∀ j : ℕ, ‖1 / w θ (-(((j + 1 : ℕ) : ℤ) + 1)) ^ p‖ ≤ c / (((j : ℝ) + 1) * (j + 2)) := fun j =>
    w_bound θ hS p hp2 _ j (by push_cast; ring)
  have s1 : Summable fun j : ℕ => 1 / w θ ((j + 1 : ℕ) : ℤ) ^ p :=
    Summable.of_norm_bounded (hasSum_tele c hc0).summable b1
  have s2 : Summable fun j : ℕ => 1 / w θ (-(((j + 1 : ℕ) : ℤ) + 1)) ^ p :=
    Summable.of_norm_bounded (hasSum_tele c hc0).summable b2
  have s1' : Summable fun j : ℕ => 1 / w θ (j : ℤ) ^ p := (summable_nat_add_iff 1).1 s1
  have s2' : Summable fun j : ℕ => 1 / w θ (-((j : ℤ) + 1)) ^ p :=
    (summable_nat_add_iff (f := fun j : ℕ => 1 / w θ (-((j : ℤ) + 1)) ^ p) 1).1 s2
  rw [tsum_of_nat_of_neg_add_one s1' s2', s1'.tsum_eq_zero_add, s2'.tsum_eq_zero_add] at hid
  set T1 := ∑' j : ℕ, 1 / w θ ((j + 1 : ℕ) : ℤ) ^ p with hT1
  set T2 := ∑' j : ℕ, 1 / w θ (-(((j + 1 : ℕ) : ℤ) + 1)) ^ p with hT2
  have n1 : ‖T1‖ ≤ c := tsum_of_norm_bounded (hasSum_tele c hc0) b1
  have n2 : ‖T2‖ ≤ c := tsum_of_norm_bounded (hasSum_tele c hc0) b2
  have w0 : w θ ((0 : ℕ) : ℤ) = Complex.I * Complex.exp (-(θ * Complex.I)) := by
    rw [w, ← neg_mul, ← Complex.ofReal_neg, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    linear_combination (Complex.sin θ) * Complex.I_sq
  have w1 : w θ (-(((0 : ℕ) : ℤ) + 1)) = Complex.I * Complex.exp (θ * Complex.I) := by
    rw [w, Complex.exp_mul_I]
    push_cast
    linear_combination -(Complex.sin θ) * Complex.I_sq
  have hI : Complex.I ^ p ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  have u0 : Complex.I ^ p * (1 / w θ ((0 : ℕ) : ℤ) ^ p) = Complex.exp ((p * θ : ℝ) * Complex.I) := by
    rw [w0, mul_pow, ← Complex.exp_nat_mul]
    have : (p : ℂ) * -(θ * Complex.I) = -((p * θ : ℝ) * Complex.I) := by push_cast; ring
    rw [this, Complex.exp_neg]
    field_simp
  have u1 : Complex.I ^ p * (1 / w θ (-(((0 : ℕ) : ℤ) + 1)) ^ p)
      = Complex.exp (-(p * θ : ℝ) * Complex.I) := by
    rw [w1, mul_pow, ← Complex.exp_nat_mul]
    have : (p : ℂ) * (θ * Complex.I) = -(-(p * θ : ℝ) * Complex.I) := by push_cast; ring
    rw [this, Complex.exp_neg]
    field_simp
  have hcos : Complex.exp ((p * θ : ℝ) * Complex.I) + Complex.exp (-(p * θ : ℝ) * Complex.I)
      = ((2 * Real.cos (p * θ) : ℝ) : ℂ) := by
    have := Complex.two_cos (((p * θ : ℝ)) : ℂ)
    rw [← this]; push_cast; ring
  refine ⟨(Complex.I ^ p * (T1 + T2)).re, ?_, ?_⟩
  · refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
    refine (norm_add_le _ _).trans ((add_le_add n1 n2).trans (le_of_eq ?_))
    rw [hc]; field_simp; ring
  · set V : ℝ := ∑' m : ℕ, (m : ℝ) ^ n * (-Real.exp (-(Real.pi * Real.cos θ / S))) ^ m with hV
    have hVc : (∑' m : ℕ, (m : ℂ) ^ n * ((-Real.exp (-(Real.pi * Real.cos θ / S)) : ℝ) : ℂ) ^ m)
        = (V : ℂ) := by rw [hV]; push_cast; rfl
    rw [hVc] at hid
    have hfac : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
    have hII : (-2 * (Real.pi : ℂ) * Complex.I) ^ p * Complex.I ^ p = (2 * Real.pi) ^ p := by
      rw [← mul_pow]; congr 1
      linear_combination -2 * (Real.pi : ℂ) * Complex.I_sq
    have e1 : (2 * (S : ℂ)) ^ p * (((2 * Real.cos (p * θ) : ℝ) : ℂ) + Complex.I ^ p * (T1 + T2))
        = (2 * Real.pi) ^ p / n.factorial * V := by
      rw [← hII, ← hcos, ← u0, ← u1]
      linear_combination Complex.I ^ p * hid
    have e2 : (((V * Real.pi ^ p) : ℝ) : ℂ) = ((n.factorial * S ^ p : ℝ) : ℂ) *
        (((2 * Real.cos (p * θ) : ℝ) : ℂ) + Complex.I ^ p * (T1 + T2)) := by
      have h2 : (2 : ℂ) ^ p ≠ 0 := pow_ne_zero _ two_ne_zero
      rw [mul_pow, mul_pow] at e1
      field_simp at e1
      push_cast at e1 ⊢
      linear_combination -e1
    have e3 := congrArg Complex.re e2
    rw [Complex.re_ofReal_mul, Complex.add_re, Complex.ofReal_re, Complex.ofReal_re] at e3
    exact e3

lemma factorial_bound (n : ℕ) (hn : 45 ≤ n) :
    (5 * ((n : ℝ) + 1)) ^ (n + 1) ≤ (2 * (n.factorial : ℝ)) ^ 2 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ n hn ih =>
    have hn' : (45 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : (1 + 1 / ((n : ℝ) + 1)) ^ (n + 1) ≤ 3 := by
      have : 1 + 1 / ((n : ℝ) + 1) ≤ Real.exp (1 / ((n : ℝ) + 1)) := by
        have := Real.add_one_le_exp (1 / ((n : ℝ) + 1)); linarith
      calc _ ≤ Real.exp (1 / ((n : ℝ) + 1)) ^ (n + 1) := by gcongr
        _ = Real.exp 1 := by
          rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp
        _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    have h2 : (5 * (((n + 1 : ℕ) : ℝ) + 1)) ^ (n + 1 + 1)
        = (5 * ((n : ℝ) + 1)) ^ (n + 1) * (1 + 1 / ((n : ℝ) + 1)) ^ (n + 1) * (5 * ((n : ℝ) + 2)) := by
      rw [← mul_pow, pow_succ]
      congr 1
      · congr 1; push_cast; field_simp
      · push_cast; ring
    rw [h2, Nat.factorial_succ]
    push_cast
    calc _ ≤ (2 * (n.factorial : ℝ)) ^ 2 * 3 * (5 * ((n : ℝ) + 2)) := by gcongr
      _ = (2 * (n.factorial : ℝ)) ^ 2 * (15 * (n + 2)) := by ring
      _ ≤ (2 * (n.factorial : ℝ)) ^ 2 * ((n : ℝ) + 1) ^ 2 := by gcongr; nlinarith
      _ = _ := by ring

/-- The angle of the `k`-th central test point. -/
noncomputable def th (n k : ℕ) : ℝ := (k * Real.pi - Real.pi / 6) / ((n + 1 : ℕ) : ℝ)

/-- The `k`-th central test point. -/
noncomputable def xc (n k : ℕ) : ℝ :=
  Real.exp (-(Real.pi * Real.cos (th n k) / Real.sin (th n k)))

lemma th_mem (n k : ℕ) (hk : 2 ≤ k) (h : 2 * k ≤ n + 1) : 0 < th n k ∧ th n k < Real.pi / 2 := by
  have hπ := Real.pi_pos
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h' : 2 * (k : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast h
  have hp : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  constructor
  · apply div_pos _ hp; nlinarith
  · rw [th, div_lt_iff₀ hp]; nlinarith

lemma cos_th (n k : ℕ) : (-1) ^ k * Real.cos ((n + 1 : ℕ) * th n k) = Real.sqrt 3 / 2 := by
  have hp : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have : ((n + 1 : ℕ) : ℝ) * th n k = k * Real.pi - Real.pi / 6 := by rw [th]; field_simp
  rw [this, Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, Real.cos_pi_div_six, zero_mul,
    add_zero, ← mul_assoc, ← mul_pow]
  simp

/-- `cot θ < 1/θ`. -/
lemma cot_lt (n k : ℕ) (hk : 2 ≤ k) (h : 2 * k ≤ n + 1) :
    Real.pi * Real.cos (th n k) / Real.sin (th n k) < (n + 1) / (k - 1 / 6) := by
  obtain ⟨h0, h1⟩ := th_mem n k hk h
  have hπ := Real.pi_pos
  have hS : 0 < Real.sin (th n k) := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hC : 0 < Real.cos (th n k) := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have ht := Real.lt_tan h0 h1
  rw [Real.tan_eq_sin_div_cos, lt_div_iff₀ hC] at ht
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hkk : (0 : ℝ) < k - 1 / 6 := by linarith
  have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have e : th n k * ((n : ℝ) + 1) = Real.pi * (k - 1 / 6) := by
    rw [th]; push_cast; field_simp
  rw [div_lt_div_iff₀ hS hkk]
  calc Real.pi * Real.cos (th n k) * (k - 1 / 6) = (th n k * Real.cos (th n k)) * (n + 1) := by
        linear_combination -Real.cos (th n k) * e
    _ < Real.sin (th n k) * (n + 1) := by gcongr
    _ = _ := by ring

lemma central (n k : ℕ) (hn : 45 ≤ n) (hk : 2 ≤ k) (h : 2 * k ≤ n + 1) (h4 : n + 1 < 4 * k ^ 2) :
    0 < xc n k ∧ xc n k < 1 ∧
      1 / 4 < (-1) ^ k * ∑' m : ℕ, (m : ℝ) ^ n * (-xc n k) ^ m := by
  obtain ⟨h0, h1⟩ := th_mem n k hk h
  have hπ := Real.pi_pos
  have hS : 0 < Real.sin (th n k) := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hC : 0 < Real.cos (th n k) := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hcot := cot_lt n k hk h
  refine ⟨Real.exp_pos _, by rw [xc, Real.exp_lt_one_iff]; simp only [neg_lt_zero]; positivity, ?_⟩
  obtain ⟨T, hT, hV⟩ := lipschitz n (by omega) (th n k) h0 h1
  change (∑' m : ℕ, (m : ℝ) ^ n * (-xc n k) ^ m) * _ = _ at hV
  set V := ∑' m : ℕ, (m : ℝ) ^ n * (-xc n k) ^ m
  set S := Real.sin (th n k) with hSd
  set c := Real.cos (th n k) with hCd
  have hn' : (45 : ℝ) ≤ n := by exact_mod_cast hn
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have h4' : (n : ℝ) + 1 < 4 * (k : ℝ) ^ 2 := by exact_mod_cast h4
  have hp : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hk1 : 11 / 12 * (k : ℝ) ≤ k - 1 / 6 := by linarith
  have hkk : (0 : ℝ) < k - 1 / 6 := by linarith
  have hk2 : 121 / 576 * ((n : ℝ) + 1) < (k - 1 / 6 : ℝ) ^ 2 := by nlinarith
  -- lower bound for the sine
  have hS2 : 121 / 144 < ((n : ℝ) + 1) * S ^ 2 := by
    have a := Real.mul_le_sin h0.le h1.le
    have e : 2 / Real.pi * th n k = 2 * (k - 1 / 6) / (n + 1) := by
      rw [th]; push_cast; field_simp
    rw [e] at a
    have a2 : (2 * (k - 1 / 6) / ((n : ℝ) + 1)) ^ 2 ≤ S ^ 2 := by gcongr
    have a3 : ((n : ℝ) + 1) * (2 * (k - 1 / 6) / ((n : ℝ) + 1)) ^ 2
        = 4 * (k - 1 / 6 : ℝ) ^ 2 / (n + 1) := by field_simp; ring
    have a4 : 121 / 144 < 4 * (k - 1 / 6 : ℝ) ^ 2 / (n + 1) := by
      rw [lt_div_iff₀ hp]; linarith
    calc (121 : ℝ) / 144 < _ := a4
      _ = _ := a3.symm
      _ ≤ _ := by gcongr
  have hT2 : |T| ≤ 144 / 121 := by
    refine hT.trans ?_
    push_cast
    rw [div_le_iff₀ (by positivity)]
    linarith
  -- the radius
  have hrad : Real.pi ^ 2 / S ^ 2 ≤ 5 * ((n : ℝ) + 1) := by
    have e : Real.pi ^ 2 / S ^ 2 = Real.pi ^ 2 + (Real.pi * c / S) ^ 2 := by
      have := Real.sin_sq_add_cos_sq (th n k)
      field_simp
      linear_combination -this
    have b : (Real.pi * c / S) ^ 2 ≤ (((n : ℝ) + 1) / (k - 1 / 6)) ^ 2 := by gcongr
    have b2 : (((n : ℝ) + 1) / (k - 1 / 6)) ^ 2 ≤ 576 / 121 * (n + 1) := by
      rw [div_pow, div_le_iff₀ (by positivity)]
      nlinarith
    have b3 : Real.pi ^ 2 ≤ 10 := by have := Real.pi_lt_d2; nlinarith
    rw [e]; linarith
  have hfac : Real.pi ^ (n + 1) ≤ 2 * n.factorial * S ^ (n + 1) := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    have g1 : (Real.pi ^ 2 / S ^ 2) ^ (n + 1) ≤ (2 * (n.factorial : ℝ)) ^ 2 :=
      (pow_le_pow_left₀ (by positivity) hrad _).trans (factorial_bound n hn)
    rw [div_pow, div_le_iff₀ (by positivity)] at g1
    calc (Real.pi ^ (n + 1)) ^ 2 = (Real.pi ^ 2) ^ (n + 1) := by ring
      _ ≤ _ := g1
      _ = _ := by ring
  have h3 : (1.732 : ℝ) ≤ Real.sqrt 3 := Real.le_sqrt_of_sq_le (by norm_num)
  have hct := cos_th n k
  have hsT : -(144 / 121) ≤ (-1 : ℝ) ^ k * T := by
    have := neg_abs_le ((-1 : ℝ) ^ k * T)
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] at this
    linarith
  have hmain : ((-1) ^ k * V) * Real.pi ^ (n + 1)
      = n.factorial * S ^ (n + 1) * (Real.sqrt 3 + (-1) ^ k * T) := by
    linear_combination (-1 : ℝ) ^ k * hV + 2 * (n.factorial : ℝ) * S ^ (n + 1) * hct
  have hpos : 0 < (n.factorial : ℝ) * S ^ (n + 1) := by
    have : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
    positivity
  have hP : 0 < Real.pi ^ (n + 1) := by positivity
  by_contra hcon
  push Not at hcon
  have q1 : ((-1) ^ k * V) * Real.pi ^ (n + 1) ≤ 1 / 4 * Real.pi ^ (n + 1) := by gcongr
  have q2 : (n.factorial : ℝ) * S ^ (n + 1) * (1 / 2) < n.factorial * S ^ (n + 1) * (Real.sqrt 3 + (-1) ^ k * T) := by
    apply mul_lt_mul_of_pos_left _ hpos; linarith
  linarith

/-! ### All large `n` -/

lemma good_large (n : ℕ) (hn : 45 ≤ n) : Good n := by
  have hπ := Real.pi_pos
  have hn' : (45 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨fun k => if 4 * k ^ 2 ≤ n + 1 then xd n k else xc n k, ?_, ?_⟩
  · intro k hk h
    by_cases h4 : 4 * k ^ 2 ≤ n + 1
    · simp only [h4, ite_true]
      obtain ⟨p1, p2, p3⟩ := direct n k hn hk h4
      refine ⟨p1, p2, ?_⟩
      rw [A_gf n _ p1 p2]
      calc (1 + xd n k) ^ (n - 1) ≤ (1 + xd n k) ^ (n + 1) :=
            pow_le_pow_right₀ (by linarith) (by omega)
        _ = (1 + xd n k) ^ (n + 1) * 1 := (mul_one _).symm
        _ < (1 + xd n k) ^ (n + 1) * _ := mul_lt_mul_of_pos_left p3 (by positivity)
        _ = _ := by ring
    · simp only [h4, ite_false]
      obtain ⟨p1, p2, p3⟩ := central n k hn hk h (by omega)
      refine ⟨p1, p2, ?_⟩
      rw [A_gf n _ p1 p2]
      set x := xc n k
      have hs : Summable fun m : ℕ => (m : ℝ) ^ n * (-x) ^ m :=
        summable_pow_mul_geometric_of_norm_lt_one n
          (by rw [norm_neg, Real.norm_eq_abs, abs_of_pos p1]; exact p2)
      have e : ∑' m : ℕ, (m : ℝ) ^ n * (-x) ^ m
          = -x * ∑' j : ℕ, ((j : ℝ) + 1) ^ n * (-x) ^ j := by
        rw [hs.tsum_eq_zero_add, ← tsum_mul_left]
        have : ((0 : ℕ) : ℝ) ^ n = 0 := by simp; omega
        rw [this, zero_mul, zero_add]
        refine tsum_congr fun j => ?_
        push_cast; rw [pow_succ]; ring
      rw [e] at p3
      set G := ∑' j : ℕ, ((j : ℝ) + 1) ^ n * (-x) ^ j
      have e2 : (-1 : ℝ) ^ k * (-x * G) = x * ((-1) ^ (k - 1) * G) := by
        obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
        simp only [Nat.add_sub_cancel]; rw [pow_succ]; ring
      rw [e2] at p3
      have e3 : 1 < (1 + x) ^ 2 * ((-1) ^ (k - 1) * G) := by
        have : 0 < (-1) ^ (k - 1) * G := by
          by_contra hc; push Not at hc
          have := mul_nonpos_of_nonneg_of_nonpos p1.le hc; linarith
        nlinarith [mul_nonneg this.le (sq_nonneg (1 - x))]
      have e4 : (1 + x) ^ (n + 1) = (1 + x) ^ (n - 1) * (1 + x) ^ 2 := by
        rw [← pow_add]; congr 1; omega
      calc (1 + x) ^ (n - 1) = (1 + x) ^ (n - 1) * 1 := (mul_one _).symm
        _ < (1 + x) ^ (n - 1) * ((1 + x) ^ 2 * ((-1) ^ (k - 1) * G)) :=
            mul_lt_mul_of_pos_left e3 (by positivity)
        _ = _ := by rw [e4]; ring
  · intro k hk h
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have h' : 2 * ((k : ℝ) + 1) ≤ n + 1 := by exact_mod_cast h
    by_cases h4 : 4 * (k + 1) ^ 2 ≤ n + 1
    · have h5 : 4 * k ^ 2 ≤ n + 1 := by nlinarith
      simp only [h4, h5, ite_true]
      apply Real.sqrt_lt_sqrt (pow_nonneg (div_nonneg (by linarith) (by linarith)) _)
      apply pow_lt_pow_left₀ _ (div_nonneg (by linarith) (by linarith)) (by omega)
      push_cast
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]; nlinarith
    · by_cases h5 : 4 * k ^ 2 ≤ n + 1
      · simp only [h4, h5, ite_true, ite_false]
        have a1 : ((k : ℝ) - 1) / (k + 1) ≤ Real.exp (-(2 / k)) := by
          have hk1 : (0 : ℝ) < k - 1 := by linarith
          have := Real.le_log_one_add_of_nonneg (x := 2 / ((k : ℝ) - 1)) (by positivity)
          have e1 : 2 * (2 / ((k : ℝ) - 1)) / (2 / ((k : ℝ) - 1) + 2) = 2 / k := by
            field_simp; ring
          have e2 : 1 + 2 / ((k : ℝ) - 1) = (((k : ℝ) - 1) / (k + 1))⁻¹ := by
            rw [inv_div]; field_simp; ring
          have hq : 0 < ((k : ℝ) - 1) / (k + 1) := by positivity
          rw [e1, e2, Real.log_inv] at this
          rw [← Real.log_le_iff_le_exp hq]; linarith
        have a2 : xd n k ≤ Real.exp (-(n / k)) := by
          rw [xd, Real.sqrt_le_left (Real.exp_pos _).le]
          calc _ ≤ Real.exp (-(2 / k)) ^ n :=
                pow_le_pow_left₀ (div_nonneg (by linarith) (by linarith)) a1 n
            _ = _ := by
              rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]; congr 1; push_cast; ring
        refine a2.trans_lt ?_
        rw [xc, Real.exp_lt_exp, neg_lt_neg_iff]
        refine (cot_lt n (k + 1) (by omega) h).trans_le ?_
        push_cast
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith
      · simp only [h4, h5, ite_false]
        obtain ⟨p0, p1⟩ := th_mem n k hk (by omega)
        obtain ⟨q0, q1⟩ := th_mem n (k + 1) (by omega) h
        have hlt : th n k < th n (k + 1) := by
          rw [th, th]
          apply div_lt_div_of_pos_right _ (by positivity)
          push_cast; linarith
        have hS1 : 0 < Real.sin (th n k) := Real.sin_pos_of_pos_of_lt_pi p0 (by linarith)
        have hS2 : 0 < Real.sin (th n (k + 1)) := Real.sin_pos_of_pos_of_lt_pi q0 (by linarith)
        have hC2 : 0 < Real.cos (th n (k + 1)) := Real.cos_pos_of_mem_Ioo ⟨by linarith, q1⟩
        have hs : Real.sin (th n k) < Real.sin (th n (k + 1)) :=
          Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) q1.le hlt
        have hc : Real.cos (th n (k + 1)) < Real.cos (th n k) :=
          Real.cos_lt_cos_of_nonneg_of_le_pi_div_two p0.le q1.le hlt
        rw [xc, xc, Real.exp_lt_exp, neg_lt_neg_iff]
        rw [div_lt_div_iff₀ hS2 hS1]
        have : Real.cos (th n (k + 1)) * Real.sin (th n k)
            < Real.cos (th n k) * Real.sin (th n (k + 1)) :=
          mul_lt_mul'' hc hs hC2.le hS1.le
        nlinarith
