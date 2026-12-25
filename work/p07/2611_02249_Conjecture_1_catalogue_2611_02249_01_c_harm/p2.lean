
lemma condA_two (C g x y : ℝ) (hC : 1 < C) (hx : 0 < x) (hxC : x ≤ C - 1)
    (hg : g = (C^2-1)/(2*C)) (hy : y = (x^2-1)/(2*x)) :
    0 ≤ (C^2-g^2)^2*(C^2-x^2) + (C^2+1)^2*(C^2*y^2-g^2*x^2) := by
  have hC0 : 0 < C := by linarith
  have : (C^2-g^2)^2*(C^2-x^2) + (C^2+1)^2*(C^2*y^2-g^2*x^2)
      = (C^2+1)^2*(C^2-x^2)*((C^2-1)^2*x^2+4*C^4)/(16*C^4*x^2) := by
    rw [hg, hy]; field_simp; ring
  rw [this]
  have : 0 < C^2-x^2 := by nlinarith
  positivity

lemma condA_three (C g x y : ℝ) (hC : 1 < C) (hx : 0 ≤ x) (hxC : x ≤ C - 1)
    (hd : 3*x^2-1 ≠ 0)
    (hg : g = (C^3-3*C)/(3*C^2-1)) (hy : y = (x^3-3*x)/(3*x^2-1)) :
    0 ≤ (C^2-g^2)^2*(C^2-x^2) + (C^2+1)^2*(C^2*y^2-g^2*x^2) := by
  have hC0 : 0 < C := by linarith
  have hC1 : 1 < C^2 := by nlinarith
  have hd2 : 3*C^2-1 ≠ 0 := by nlinarith
  have : (C^2-g^2)^2*(C^2-x^2) + (C^2+1)^2*(C^2*y^2-g^2*x^2)
      = (C^2+1)^2*(C^2-x^2)*(8*C^2)*((18*C^6-18*C^4+6*C^2+10)*x^4
        + (42*C^6-18*C^4-2*C^2-6)*x^2+8*C^2*(C^2-1)^2)/((3*x^2-1)^2*(3*C^2-1)^4) := by
    have g1 : g*(3*C^2-1) = C^3-3*C := by rw [hg]; exact div_mul_cancel₀ _ hd2
    have y1 : y*(3*x^2-1) = x^3-3*x := by rw [hy]; exact div_mul_cancel₀ _ hd
    rw [eq_div_iff (mul_ne_zero (pow_ne_zero _ hd) (pow_ne_zero _ hd2))]
    have e : ((C^2-g^2)^2*(C^2-x^2) + (C^2+1)^2*(C^2*y^2-g^2*x^2))*((3*x^2-1)^2*(3*C^2-1)^4)
      = (C^2*(3*C^2-1)^2-(g*(3*C^2-1))^2)^2*(C^2-x^2)*(3*x^2-1)^2
        + (C^2+1)^2*(C^2*(y*(3*x^2-1))^2*(3*C^2-1)^4
          - (g*(3*C^2-1))^2*(3*C^2-1)^2*x^2*(3*x^2-1)^2) := by ring
    rw [e, g1, y1]; ring
  rw [this]
  have h1 : 0 < C^2-x^2 := by nlinarith
  have h2 : 0 ≤ 18*C^6-18*C^4+6*C^2+10 := by
    have : 0 ≤ C^4*(C^2-1) := mul_nonneg (by positivity) (by linarith)
    nlinarith
  have h3 : 0 ≤ 42*C^6-18*C^4-2*C^2-6 := by
    have a1 : 0 ≤ C^4*(C^2-1) := mul_nonneg (by positivity) (by linarith)
    have a2 : 0 ≤ C^2*(C^2-1) := mul_nonneg (by positivity) (by linarith)
    nlinarith
  positivity

lemma condA_j_two (C g x y : ℝ) (hC : 1 < C) (hg0 : 0 < g) (hg : 2*g ≤ C)
    (hx : x = (C^2-1)/(2*C)) (hy : y = (g^2-1)/(2*g)) :
    0 ≤ (C^2-g^2)^2*(C^2-x^2) + (C^2+1)^2*(C^2*y^2-g^2*x^2) := by
  have hC0 : 0 < C := by linarith
  have : (C^2-g^2)^2*(C^2-x^2) + (C^2+1)^2*(C^2*y^2-g^2*x^2)
      = (C^2+1)*(C^2-g^2)*((C^2-g^2)*(3*C^2-1)*g^2 - (C^2+1)*((2*C^2-1)*g^2-C^2))
        /(4*C^2*g^2) := by
    rw [hx, hy]; field_simp; ring
  rw [this]
  have hY : g^2 ≤ C^2/4 := by nlinarith
  have hY0 : 0 < g^2 := by positivity
  have hK : 1 < C^2 := by nlinarith
  have h1 : 0 < C^2-g^2 := by nlinarith
  have h2 : 0 ≤ (C^2-g^2)*(3*C^2-1)*g^2 - (C^2+1)*((2*C^2-1)*g^2-C^2) := by
    generalize g^2 = Y at *
    generalize C^2 = K at *
    have e : (K-Y)*(3*K-1)*Y - (K+1)*((2*K-1)*Y-K)
      = (3*K-1)*Y*(K/4-Y) + ((K+1)*(K-4*Y) + Y*(K+4)*(K+5)/4) := by ring
    rw [e]
    have a1 : 0 ≤ (3*K-1)*Y*(K/4-Y) :=
      mul_nonneg (mul_nonneg (by linarith) hY0.le) (by linarith)
    have a2 : 0 ≤ (K+1)*(K-4*Y) := mul_nonneg (by linarith) (by linarith)
    have a3 : 0 ≤ Y*(K+4)*(K+5)/4 := by
      have : 0 < K := by linarith
      positivity
    linarith
  exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) h1.le) h2) (by positivity)

lemma tan_mul (θ : ℝ) (h0 : 0 < θ) (k : ℕ) (hk : k*θ ≤ Real.pi) :
    k*Real.sin θ*Real.cos (k*θ) ≤ Real.cos θ*Real.sin (k*θ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast at hk ⊢
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp; linarith [mul_comm (Real.sin θ) (Real.cos θ)]
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk0
    have hθ : θ ≤ Real.pi/2 := by nlinarith
    have ih' := ih (by nlinarith)
    have hc := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hθ
    have hS := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity : 0 ≤ (k:ℝ)*θ) (by nlinarith)
    have e : ((k:ℝ)+1)*θ = k*θ+θ := by ring
    rw [e, Real.sin_add, Real.cos_add]
    have h1 := mul_nonneg hc (sub_nonneg.2 ih')
    have h2 : 0 ≤ ((k:ℝ)+1)*(Real.sin θ)^2*Real.sin (k*θ) := by positivity
    nlinarith

lemma condA_big (C g x y φ : ℝ) (hK : 7 ≤ C^2) (hC : 0 < C) (hg : 0 ≤ g) (hx : 0 ≤ x)
    (hg3 : g ≤ (C^3-3*C)/(3*C^2-1)) (hx3 : x ≤ (C^3-3*C)/(3*C^2-1))
    (hφ : 0 < φ) (hgx : g*x ≤ C/φ) (hy : 1/φ^2-2/3 ≤ y^2) :
    0 ≤ (C^2-g^2)^2*(C^2-x^2) + (C^2+1)^2*(C^2*y^2-g^2*x^2) := by
  have hd : 0 < 3*C^2-1 := by linarith
  have key : ∀ u, 0 ≤ u → u ≤ (C^3-3*C)/(3*C^2-1) →
      8*C^2*(C^4-1)/(3*C^2-1)^2 ≤ C^2-u^2 := by
    intro u hu h
    have h2 := pow_le_pow_left₀ hu h 2
    have : 8*C^2*(C^4-1)/(3*C^2-1)^2 = C^2 - ((C^3-3*C)/(3*C^2-1))^2 := by
      rw [div_pow, eq_sub_iff_add_eq, ← add_div, div_eq_iff (pow_ne_zero _ hd.ne')]; ring
    linarith
  have k1 := key g hg hg3
  have k2 := key x hx hx3
  set W := 8*C^2*(C^4-1)/(3*C^2-1)^2 with hW
  have hW0 : 0 ≤ W := by
    have : 0 ≤ C^4-1 := by nlinarith
    positivity
  have h1 : W^2*W ≤ (C^2-g^2)^2*(C^2-x^2) :=
    mul_le_mul (pow_le_pow_left₀ hW0 k1 2) k2 hW0 (sq_nonneg _)
  have h2 : 2/3*C^2*(C^2+1)^2 ≤ W^2*W := by
    have : W^2*W = 512*C^6*(C^4-1)^3/(3*C^2-1)^6 := by rw [hW]; field_simp; ring
    rw [this, le_div_iff₀ (by positivity)]
    obtain ⟨u, hu⟩ : ∃ u, C^2 = 7+u := ⟨C^2-7, by ring⟩
    have hu0 : 0 ≤ u := by linarith
    have e6 : C^6 = (7+u)^3 := by rw [← hu]; ring
    have e4 : C^4 = (7+u)^2 := by rw [← hu]; ring
    rw [e6, e4, hu]
    have : 0 ≤ 768*(7+u)^2*(6+u)^3*(8+u) - (3*(7+u)-1)^6 := by
      ring_nf; positivity
    have h3 : 0 ≤ 2/3*(7+u)*(8+u)^2*(768*(7+u)^2*(6+u)^3*(8+u) - (3*(7+u)-1)^6) :=
      mul_nonneg (by positivity) this
    nlinarith
  have h3 : g^2*x^2 ≤ C^2/φ^2 := by
    have := pow_le_pow_left₀ (mul_nonneg hg hx) hgx 2
    rwa [mul_pow, div_pow] at this
  have h4 : -(2/3*C^2) ≤ C^2*y^2-g^2*x^2 := by
    have := mul_le_mul_of_nonneg_left hy (sq_nonneg C)
    have e : C^2*(1/φ^2-2/3) = C^2/φ^2 - 2/3*C^2 := by ring
    linarith
  have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg (C^2+1))
  nlinarith

set_option maxHeartbeats 2000000 in
lemma condA (n p j : ℕ) (hn : 5 ≤ n) (hp : 2 ≤ p) (hpn : 2*p < n) (hj : 2 ≤ j) (hjn : 2*j ≤ n)
    (θ : ℝ) (hθ : θ = Real.pi/n) (hS : Real.sin (p*(j*θ)) ≠ 0) (C g x y : ℝ)
    (hCd : C = Real.cos θ/Real.sin θ) (hgd : g = Real.cos (p*θ)/Real.sin (p*θ))
    (hxd : x = Real.cos (j*θ)/Real.sin (j*θ)) (hyd : y = Real.cos (p*(j*θ))/Real.sin (p*(j*θ))) :
    1 < C ∧ 0 ≤ g ∧ 0 ≤ x ∧ x ≤ C-1 ∧ C^2+1 ≤ 2*(C^2-g^2) ∧
    0 ≤ (C^2-g^2)^2*(C^2-x^2) + (C^2+1)^2*(C^2*y^2-g^2*x^2) := by
  have hpi := Real.pi_pos
  have hn0 : (0:ℝ) < n := by positivity
  have hnr : (5:ℝ) ≤ n := by exact_mod_cast hn
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hnθ : n*θ = Real.pi := by rw [hθ]; field_simp
  have hpr : (2:ℝ) ≤ p := by exact_mod_cast hp
  have hjr : (2:ℝ) ≤ j := by exact_mod_cast hj
  have hq : p*θ < Real.pi/2 := by
    have : (2:ℝ)*p < n := by exact_mod_cast hpn
    nlinarith
  have ha : j*θ ≤ Real.pi/2 := by
    have : (2:ℝ)*j ≤ n := by exact_mod_cast hjn
    nlinarith
  have hθ4 : θ < Real.pi/4 := by nlinarith
  have sθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have cθ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have sq : 0 < Real.sin (p*θ) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have cq : 0 < Real.cos (p*θ) := Real.cos_pos_of_mem_Ioo ⟨by nlinarith, by linarith⟩
  have sa : 0 < Real.sin (j*θ) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have ca : 0 ≤ Real.cos (j*θ) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by nlinarith) ha
  have hC1 : 1 < C := by
    rw [hCd, lt_div_iff₀ sθ, one_mul, ← Real.cos_pi_div_two_sub]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two hθ0.le (by linarith) (by linarith)
  have hC0 : 0 < C := by linarith
  have hg0 : 0 < g := by rw [hgd]; positivity
  have hx0 : 0 ≤ x := by rw [hxd]; positivity
  have two : ∀ u, Real.sin u ≠ 0 → Real.cos (2*u)/Real.sin (2*u)
      = ((Real.cos u/Real.sin u)^2-1)/(2*(Real.cos u/Real.sin u)) := by
    intro u hu
    rw [Real.sin_two_mul, Real.cos_two_mul']
    by_cases hc : Real.cos u = 0
    · simp [hc]
    · field_simp
  have three : ∀ u, Real.sin u ≠ 0 → Real.cos (3*u)/Real.sin (3*u)
      = ((Real.cos u/Real.sin u)^3-3*(Real.cos u/Real.sin u))/(3*(Real.cos u/Real.sin u)^2-1) := by
    intro u hu
    have h1 : Real.sin (3*u) = (Real.sin u)^3*(3*(Real.cos u/Real.sin u)^2-1) := by
      rw [Real.sin_three_mul]; field_simp
      linear_combination (-3)*(Real.sin_sq_add_cos_sq u)
    have h2 : Real.cos (3*u)
        = (Real.sin u)^3*((Real.cos u/Real.sin u)^3-3*(Real.cos u/Real.sin u)) := by
      rw [Real.cos_three_mul]; field_simp
      linear_combination (3*Real.cos u)*(Real.sin_sq_add_cos_sq u)
    rw [h1, h2, mul_div_mul_left _ _ (pow_ne_zero 3 hu)]
  have b2 : ∀ v, 2*θ ≤ v → v < Real.pi → Real.cos v/Real.sin v ≤ (C^2-1)/(2*C) := by
    intro v h1 h2
    have := cot_anti (by linarith) h1 h2
    rwa [two θ sθ.ne', ← hCd] at this
  have b3 : ∀ v, 3*θ ≤ v → v < Real.pi → Real.cos v/Real.sin v ≤ (C^3-3*C)/(3*C^2-1) := by
    intro v h1 h2
    have := cot_anti (by linarith) h1 h2
    rwa [three θ sθ.ne', ← hCd] at this
  have hg2 : g ≤ (C^2-1)/(2*C) := by rw [hgd]; exact b2 _ (by nlinarith) (by linarith)
  have hx2 : x ≤ (C^2-1)/(2*C) := by rw [hxd]; exact b2 _ (by nlinarith) (by linarith)
  have hg2' : 2*C*g ≤ C^2-1 := by rw [le_div_iff₀ (by positivity)] at hg2; linarith
  have hx2' : 2*C*x ≤ C^2-1 := by rw [le_div_iff₀ (by positivity)] at hx2; linarith
  have hxC : x ≤ C-1 := by
    by_contra h
    push Not at h
    nlinarith
  refine ⟨hC1, hg0.le, hx0, hxC, ?_, ?_⟩
  · have h1 := pow_le_pow_left₀ (by positivity) hg2' 2
    have h2 : 0 ≤ C^2-1 := by nlinarith
    by_contra h
    push Not at h
    nlinarith [mul_pos (pow_pos hC0 2) (sub_pos.2 h)]
  · rcases eq_or_lt_of_le hp with rfl | hp3
    · have hsin : Real.sin (2*(j*θ)) ≠ 0 := by simpa using hS
      have hx00 : 0 < x := by
        apply lt_of_le_of_ne hx0
        intro h
        apply hsin
        have : Real.cos (j*θ) = 0 := by
          rw [hxd] at h
          rcases div_eq_zero_iff.1 h.symm with h | h
          · exact h
          · exact absurd h sa.ne'
        rw [Real.sin_two_mul, this]; ring
      apply condA_two C g x y hC1 hx00 hxC
      · rw [hgd, hCd]; exact_mod_cast two θ sθ.ne'
      · rw [hyd, hxd]; exact_mod_cast two (j*θ) sa.ne'
    rcases eq_or_lt_of_le hj with rfl | hj3
    · apply condA_j_two C g x y hC1 hg0 (by nlinarith)
      · rw [hxd, hCd]; exact_mod_cast two θ sθ.ne'
      · rw [hyd, hgd, show (p:ℝ)*(((2:ℕ):ℝ)*θ) = 2*(p*θ) by push_cast; ring]
        exact two (p*θ) sq.ne'
    rcases eq_or_lt_of_le (show 3 ≤ p by omega) with hp3 | hp4
    · have hp3' : p = 3 := hp3.symm
      subst hp3'
      have hsin : Real.sin (3*(j*θ)) ≠ 0 := by simpa using hS
      apply condA_three C g x y hC1 hx0 hxC
      · intro h
        apply hsin
        rw [hxd] at h
        have : Real.sin (3*(j*θ))
            = (Real.sin (j*θ))^3*(3*(Real.cos (j*θ)/Real.sin (j*θ))^2-1) := by
          have := sa.ne'
          rw [Real.sin_three_mul]; field_simp
          linear_combination (-3)*(Real.sin_sq_add_cos_sq (j*θ))
        rw [this, h, mul_zero]
      · rw [hgd, hCd]; exact_mod_cast three θ sθ.ne'
      · rw [hyd, hxd]; exact_mod_cast three (j*θ) sa.ne'
    · have hp4r : (4:ℝ) ≤ p := by exact_mod_cast (by omega : 4 ≤ p)
      have hj3r : (3:ℝ) ≤ j := by exact_mod_cast (by omega : 3 ≤ j)
      have hn9 : (9:ℝ) ≤ n := by exact_mod_cast (by omega : 9 ≤ n)
      have ha0 : 0 < j*θ := by positivity
      have hK : 7 ≤ C^2 := by
        have h1 : θ ≤ 0.35 := by nlinarith [Real.pi_lt_d2]
        have h2 : Real.sin θ ≤ 0.35 := (Real.sin_lt hθ0).le.trans h1
        have h3 : (Real.sin θ)^2 ≤ 0.1225 := by nlinarith
        rw [hCd, div_pow, le_div_iff₀ (by positivity), Real.cos_sq']
        linarith
      apply condA_big C g x y (p*(j*θ)) hK hC0 hg0.le hx0 _ _ (by positivity)
      · -- g x ≤ C/φ
        have h1 : g ≤ C/p := by
          have := tan_mul θ hθ0 p (by linarith)
          rw [hgd, hCd, div_div, div_le_div_iff₀ sq (by positivity)]
          linarith
        have h2 : x ≤ 1/(j*θ) := by
          rw [hxd, div_le_div_iff₀ sa ha0, one_mul]
          rcases eq_or_lt_of_le ha with h | h
          · rw [h]; simp
          · have h3 := (Real.lt_tan ha0 h).le
            have h4 := Real.cos_pos_of_mem_Ioo ⟨by linarith, h⟩
            rw [Real.tan_eq_sin_div_cos, le_div_iff₀ h4] at h3
            linarith
        calc g*x ≤ (C/p)*(1/(j*θ)) := mul_le_mul h1 h2 hx0 (by positivity)
          _ = C/(p*(j*θ)) := by field_simp
      · -- y² ≥ 1/φ² - 2/3
        have h1 := sin_sq_bound (p*(j*θ))
        have h2 : 0 < (Real.sin (p*(j*θ)))^2 := by positivity
        have hφ : 0 < p*(j*θ) := by positivity
        rw [hyd, div_pow, le_div_iff₀ h2, Real.cos_sq']
        have h3 := div_le_div_of_nonneg_right h1 (by positivity : 0 ≤ 3*(p*(j*θ))^2)
        have h4 : (Real.sin (p*(j*θ)))^2*(3+(p*(j*θ))^2)/(3*(p*(j*θ))^2)
            = (1/(p*(j*θ))^2-2/3)*(Real.sin (p*(j*θ)))^2 + (Real.sin (p*(j*θ)))^2 := by
          field_simp; ring
        have h5 : 3*(p*(j*θ))^2/(3*(p*(j*θ))^2) = 1 := div_self (by positivity)
        linarith
      · rw [hgd]; exact b3 _ (by nlinarith) (by linarith)
      · rw [hxd]; exact b3 _ (by nlinarith) (by linarith)
