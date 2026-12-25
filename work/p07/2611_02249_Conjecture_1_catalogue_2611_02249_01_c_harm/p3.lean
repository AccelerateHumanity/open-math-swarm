
lemma geo (ψ : ℝ) (hψ : Real.sin ψ ≠ 0) (p : ℕ) :
    ∑ s ∈ Finset.range p, (cexp (-2*ψ*I))^s
      = (1-(cexp (-2*ψ*I))^p)*(1-I*((Real.cos ψ/Real.sin ψ : ℝ):ℂ))/2 := by
  have hs : ((Real.sin ψ : ℝ):ℂ) ≠ 0 := by exact_mod_cast hψ
  have hsc : ((Real.sin ψ : ℝ):ℂ)^2 + ((Real.cos ψ : ℝ):ℂ)^2 = 1 := by
    exact_mod_cast Real.sin_sq_add_cos_sq ψ
  have hu : cexp (-2*ψ*I) = ((Real.cos ψ:ℝ) - (Real.sin ψ:ℝ)*I)^2 := by
    rw [show -2*(ψ:ℂ)*I = ((2:ℕ):ℂ)*((-ψ:ℝ)*I) by push_cast; ring, Complex.exp_nat_mul,
      Complex.exp_mul_I]
    push_cast [Complex.cos_neg, Complex.sin_neg]; ring
  have h1 : (1-cexp (-2*ψ*I))*(1-I*((Real.cos ψ/Real.sin ψ : ℝ):ℂ)) = 2 := by
    rw [hu, ofReal_div]
    generalize ((Real.sin ψ : ℝ):ℂ) = s at *
    generalize ((Real.cos ψ : ℝ):ℂ) = c at *
    field_simp
    linear_combination (norm := (ring_nf; simp only [I_sq, I_pow_three]; ring_nf)) (s + I*c)*hsc
  have h2 := mul_neg_geom_sum (cexp (-2*ψ*I)) p
  linear_combination (norm := ring_nf) (1/2)*(1-I*((Real.cos ψ/Real.sin ψ : ℝ):ℂ))*h2
    - (1/2)*(∑ s ∈ Finset.range p, (cexp (-2*ψ*I))^s)*h1

lemma expsq (ψ : ℝ) (p : ℕ) : (cexp (-2*ψ*I))^p
    = ((Real.cos (p*ψ):ℝ) - (Real.sin (p*ψ):ℝ)*I)^2 := by
  rw [← Complex.exp_nat_mul,
    show (p:ℂ)*(-2*(ψ:ℂ)*I) = ((2:ℕ):ℂ)*((-(p*ψ):ℝ)*I) by push_cast; ring,
    Complex.exp_nat_mul, Complex.exp_mul_I]
  push_cast [Complex.cos_neg, Complex.sin_neg]; ring

/-- closed form of one coefficient -/
lemma quot (θ ψ τ : ℝ) (p : ℕ) (hθ : Real.sin θ ≠ 0) (hψ : Real.sin ψ ≠ 0) (T L S K X : ℝ)
    (hT : T = 1-2*τ)
    (hL : L = Real.cos (p*θ)*T - Real.sin (p*θ)*(Real.cos θ/Real.sin θ))
    (hS : S = Real.sin (p*ψ-p*θ)) (hK : K = Real.cos (p*ψ-p*θ))
    (hX : X = -T*Real.sin (p*θ)*S + Real.sin (p*θ)*(Real.cos θ/Real.sin θ)*K
      - (Real.cos ψ/Real.sin ψ)*Real.sin (p*ψ)) :
    ((1-(cexp (-2*ψ*I))^p)/(∑ s ∈ Finset.range p, (cexp (-2*ψ*I))^s
      - ∑ s ∈ Finset.range p, (cexp (-2*θ*I))^s
      + (τ:ℂ)*((cexp (-2*ψ*I))^p - (cexp (-2*θ*I))^p))).im
    = -2*(Real.sin (p*ψ)*X/((L*S)^2+X^2)) := by
  rw [geo ψ hψ, geo θ hθ, expsq ψ, expsq θ]
  rw [Real.sin_sub] at hS
  rw [Real.cos_sub] at hK
  have hab := Real.sin_sq_add_cos_sq (p*ψ)
  have hcs := Real.sin_sq_add_cos_sq (p*θ)
  generalize Real.cos ψ/Real.sin ψ = G at *
  generalize Real.cos θ/Real.sin θ = C at *
  generalize Real.sin (p*ψ) = b at *
  generalize Real.cos (p*ψ) = a at *
  generalize Real.sin (p*θ) = s at *
  generalize Real.cos (p*θ) = c at *
  have hw : ((a:ℂ) - b*I) ≠ 0 := by
    intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp at h1 h2
    rw [h1, h2] at hab; norm_num at hab
  have hN : 1-((a:ℂ)-b*I)^2 = (I*((a:ℂ)-b*I))*((2*b:ℝ):ℂ) := by
    apply Complex.ext
    · simp [pow_two]; linear_combination -hab
    · simp [pow_two]; ring
  have hD : (1-((a:ℂ)-b*I)^2)*(1-I*(G:ℂ))/2 - (1-((c:ℂ)-s*I)^2)*(1-I*(C:ℂ))/2
      + (τ:ℂ)*(((a:ℂ)-b*I)^2 - ((c:ℂ)-s*I)^2) = (I*((a:ℂ)-b*I))*(((L*S:ℝ):ℂ)+(X:ℂ)*I) := by
    have hN' : 1-((c:ℂ)-s*I)^2 = (I*((c:ℂ)-s*I))*((2*s:ℝ):ℂ) := by
      apply Complex.ext
      · simp [pow_two]; linear_combination -hcs
      · simp [pow_two]; ring
    rw [hN, hN', hX, hL, hS, hK, hT]
    apply Complex.ext
    · simp [pow_two]
      linear_combination (C*c*s - 2*s^2*τ + s^2 + τ)*hab + (2*b^2*τ-b^2-τ)*hcs
    · simp [pow_two]
      linear_combination (-C*s^2 - 2*c*s*τ + c*s)*hab + (2*a*b*τ-a*b)*hcs
  rw [hD, hN, mul_div_mul_left _ _ (mul_ne_zero I_ne_zero hw), Complex.div_im]
  have : Complex.normSq (((L*S:ℝ):ℂ)+(X:ℂ)*I) = (L*S)^2+X^2 := by
    rw [Complex.normSq_add_mul_I]
  rw [this]
  simp
  ring

set_option maxHeartbeats 2000000 in
/-- the real pair inequality -/
lemma pair (n p j : ℕ) (hn : 5 ≤ n) (hp : 2 ≤ p) (hpn : 2*p < n) (hj : 2 ≤ j) (hjn : 2*j ≤ n)
    (θ : ℝ) (hθ : θ = Real.pi/n) (T L S K C s c Gp Gm Xp Xm : ℝ)
    (hC : C = Real.cos θ/Real.sin θ) (hs : s = Real.sin (p*θ)) (hc : c = Real.cos (p*θ))
    (hS : S = Real.sin (p*(j*θ))) (hK : K = Real.cos (p*(j*θ)))
    (hGp : Gp = Real.cos (θ+j*θ)/Real.sin (θ+j*θ)) (hGm : Gm = Real.cos (θ-j*θ)/Real.sin (θ-j*θ))
    (hT1 : -1 ≤ T) (hT2 : s*C*T ≤ c) (hL : L = c*T - s*C)
    (hXp : Xp = -T*s*S + s*C*K - Gp*(s*K+c*S)) (hXm : Xm = T*s*S + s*C*K - Gm*(s*K-c*S)) :
    0 ≤ (s*K+c*S)*Xp/((L*S)^2+Xp^2) + (s*K-c*S)*Xm/((L*S)^2+Xm^2) := by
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
  have h2a : 2*θ ≤ j*θ := by nlinarith
  have sθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have sq : 0 < s := by
    rw [hs]; exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have sa : 0 < Real.sin (j*θ) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have sp : 0 < Real.sin (θ+j*θ) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have sm : 0 < Real.sin (j*θ-θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have cm : 0 ≤ Real.cos (j*θ-θ) :=
    Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  have hGm' : Gm = -(Real.cos (j*θ-θ)/Real.sin (j*θ-θ)) := by
    rw [hGm, ← Real.cos_neg, ← neg_neg (Real.sin (θ-j*θ)), ← Real.sin_neg, neg_sub, div_neg]
  have hCp : 0 < C := by
    rw [hC]; exact div_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩) sθ
  by_cases hS0 : S = 0
  · have h1 : Gp ≤ C := by rw [hGp, hC]; exact cot_anti hθ0 (by nlinarith) (by linarith)
    have h2 : Gm ≤ C := by
      have : 0 ≤ Real.cos (j*θ-θ)/Real.sin (j*θ-θ) := by positivity
      linarith
    have e1 : (s*K+c*S)*Xp = (s*K)^2*(C-Gp) := by rw [hXp, hS0]; ring
    have e2 : (s*K-c*S)*Xm = (s*K)^2*(C-Gm) := by rw [hXm, hS0]; ring
    rw [e1, e2]
    have := sub_nonneg.2 h1
    have := sub_nonneg.2 h2
    positivity
  obtain ⟨hC1, hg0, hx0, hxC, hLc, hA⟩ := condA n p j hn hp hpn hj hjn θ hθ (hS ▸ hS0)
    C (c/s) (Real.cos (j*θ)/Real.sin (j*θ)) (K/S) hC (by rw [hs, hc]) rfl (by rw [hS, hK])
  set x := Real.cos (j*θ)/Real.sin (j*θ) with hx
  have gp : (C+x)*Gp = x*C-1 := by
    rw [hGp, hC, hx, Real.sin_add, Real.cos_add]
    rw [Real.sin_add] at sp
    have := sp.ne'
    field_simp
    ring
  have gm : (C-x)*Gm = -(x*C+1) := by
    have e1 : C-x = Real.sin (j*θ-θ)/(Real.sin θ*Real.sin (j*θ)) := by
      rw [hC, hx, Real.sin_sub]; field_simp
    have e2 : x*C+1 = Real.cos (j*θ-θ)/(Real.sin θ*Real.sin (j*θ)) := by
      rw [hC, hx, Real.cos_sub]; field_simp
    rw [hGm', e1, e2]
    have h3 := sm.ne'
    generalize Real.sin (j*θ-θ) = σ at h3 ⊢
    generalize Real.cos (j*θ-θ) = κ
    field_simp
  have hsn := sq.ne'
  have t0 : 0 ≤ c/s - T*C := by
    have : c/s - T*C = (c-s*C*T)/s := by field_simp
    rw [this]; exact div_nonneg (by linarith) sq.le
  have main := core C (c/s) x (K/S) (c/s-T*C) hC1 hg0 hLc hxC (by linarith) t0
    (by nlinarith) hA (C*Xp/(S*s)) (-(C*Xm/(S*s)))
    (by rw [hXp]; field_simp; linear_combination (-(C*(s*K+c*S)))*gp)
    (by rw [hXm]; field_simp; linear_combination (-(C*(s*K-c*S)))*gm)
  have hLL : L = -(s*(C^2-(c/s)^2+(c/s)*(c/s-T*C))/C) := by
    rw [hL]; field_simp; ring
  set Λ := C^2-(c/s)^2+(c/s)*(c/s-T*C) with hΛ
  have hΛp : 0 < Λ := by nlinarith [mul_nonneg hg0 t0]
  have t1 : (s*K+c*S)*Xp/((L*S)^2+Xp^2)
      = C*((c/s+K/S)*(C*Xp/(S*s))/(Λ^2+(C*Xp/(S*s))^2)) := by
    have d1 : 0 < Λ^2+(C*Xp/(S*s))^2 := by positivity
    have d2 : (L*S)^2+Xp^2 = (S*s/C)^2*(Λ^2+(C*Xp/(S*s))^2) := by
      rw [hLL]; field_simp
    have n1 : (s*K+c*S)*Xp = (S*s/C)^2*(C*((c/s+K/S)*(C*Xp/(S*s)))) := by field_simp; ring
    rw [d2, n1, mul_div_mul_left _ _ (by positivity), mul_div_assoc]
  have t2 : (s*K-c*S)*Xm/((L*S)^2+Xm^2)
      = C*((c/s-K/S)*(-(C*Xm/(S*s)))/(Λ^2+(-(C*Xm/(S*s)))^2)) := by
    have d1 : 0 < Λ^2+(-(C*Xm/(S*s)))^2 := by positivity
    have d2 : (L*S)^2+Xm^2 = (S*s/C)^2*(Λ^2+(-(C*Xm/(S*s)))^2) := by
      rw [hLL]; field_simp
    have n1 : (s*K-c*S)*Xm = (S*s/C)^2*(C*((c/s-K/S)*(-(C*Xm/(S*s))))) := by field_simp; ring
    rw [d2, n1, mul_div_mul_left _ _ (by positivity), mul_div_assoc]
  rw [t1, t2, ← mul_add]
  exact mul_nonneg hCp.le main

/-- The root of unity `μ = exp(-2πi/n)` of the source. -/
noncomputable def mu (n : ℕ) : ℂ := cexp (-2 * Real.pi * I / n)

/-- `F(k) = ∑_{s=0}^{m} μ^{sk}`. -/
noncomputable def F (n m k : ℕ) : ℂ := ∑ s ∈ Finset.range (m + 1), mu n ^ (s * k)

/-- The coefficient `c_j(τ)` of `|η̂(j)|²` in the second-order expansion of Theorem 7 of the source:
`c_j(τ) = (2/n) sin(πp/n) Im[(1 - μ^{p(j+1)}) / (F(j+1) - F(1) + τ(μ^{p(j+1)} - μ^p))]`,
where `p = m + 1`. -/
noncomputable def coeff (n m j : ℕ) (τ : ℝ) : ℝ :=
  2 / n * Real.sin (Real.pi * (m + 1 : ℕ) / n) *
    ((1 - mu n ^ ((m + 1) * (j + 1))) /
      (F n m (j + 1) - F n m 1 + (τ : ℂ) * (mu n ^ ((m + 1) * (j + 1)) - mu n ^ (m + 1)))).im

/-- The threshold `τ*_m = sin(πm/n) / (2 cos(π/n) sin(π(m+1)/n))`. -/
noncomputable def tauStar (n m : ℕ) : ℝ :=
  Real.sin (Real.pi * m / n) / (2 * Real.cos (Real.pi / n) * Real.sin (Real.pi * (m + 1 : ℕ) / n))

/-- Conjecture 1 of P. Chebotarev, "How the eigenvalue region of standardized Laplacians leaves the
2005 polygon", arXiv:2611.02249: for all `n ≥ 5`, `m ≥ 1` with `2(m+1) < n`, every pair sum
`c_j(τ) + c_{n-j}(τ)`, `2 ≤ j ≤ n/2`, is nonpositive for `τ*_m ≤ τ ≤ 1`. -/
def Statement : Prop :=
  ∀ n m j : ℕ, 5 ≤ n → 1 ≤ m → 2 * (m + 1) < n → 2 ≤ j → 2 * j ≤ n →
    ∀ τ : ℝ, tauStar n m ≤ τ → τ ≤ 1 → coeff n m j τ + coeff n m (n - j) τ ≤ 0

set_option maxHeartbeats 2000000 in
theorem solution : Statement := by
  intro n m j hn hm hmn hj hjn τ hτ1 hτ2
  have hpi := Real.pi_pos
  have hn0 : (0:ℝ) < n := by positivity
  have hnc : (n:ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
  have hnr : (5:ℝ) ≤ n := by exact_mod_cast hn
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = Real.pi/n := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hnθ : n*θ = Real.pi := by rw [hθ]; field_simp
  have hnθc : (n:ℂ)*(θ:ℂ) = (Real.pi:ℂ) := by exact_mod_cast hnθ
  obtain ⟨p, hp⟩ : ∃ p, p = m+1 := ⟨_, rfl⟩
  have hpr : (2:ℝ) ≤ p := by exact_mod_cast (by omega : 2 ≤ p)
  have hjr : (2:ℝ) ≤ j := by exact_mod_cast hj
  have hq : p*θ < Real.pi/2 := by
    have : (2:ℝ)*p < n := by exact_mod_cast (by omega : 2*p < n)
    nlinarith
  have ha : j*θ ≤ Real.pi/2 := by
    have : (2:ℝ)*j ≤ n := by exact_mod_cast hjn
    nlinarith
  have hθ4 : θ < Real.pi/4 := by nlinarith
  have h2a : 2*θ ≤ j*θ := by nlinarith
  have sθ : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ0 (by linarith)
  have cθ : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have sq : 0 < Real.sin (p*θ) := Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)
  have sp : Real.sin (θ+j*θ) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith)).ne'
  have sm : Real.sin (θ-j*θ) ≠ 0 := by
    have : 0 < Real.sin (j*θ-θ) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    rw [← neg_sub, Real.sin_neg]
    exact (neg_neg_of_pos this).ne
  have m1 : mu n = cexp (-2*(θ:ℂ)*I) := by
    unfold mu; congr 1; rw [hθ]; push_cast; ring
  have mp : mu n^(j+1) = cexp (-2*((θ+j*θ:ℝ):ℂ)*I) := by
    rw [m1, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have mm : mu n^(n-j+1) = cexp (-2*((θ-j*θ:ℝ):ℂ)*I) := by
    rw [m1, ← Complex.exp_nat_mul]
    have h1 : ((n-j+1:ℕ):ℂ) = (n:ℂ)-j+1 := by
      push_cast [Nat.cast_sub (by omega : j ≤ n)]; ring
    have h2 : ((n-j+1:ℕ):ℂ)*(-2*(θ:ℂ)*I) = -2*((θ-j*θ:ℝ):ℂ)*I - 2*Real.pi*I := by
      rw [h1]; push_cast; linear_combination (-2*I)*hnθc
    rw [h2, Complex.exp_periodic.sub_eq]
  have hF : ∀ k, F n m k = ∑ s ∈ Finset.range p, (mu n^k)^s := by
    intro k; unfold F; rw [hp]
    exact Finset.sum_congr rfl fun s _ => by rw [← pow_mul, mul_comm]
  have hco : ∀ k, coeff n m k τ = 2/n*Real.sin (p*θ)*((1-(mu n^(k+1))^p)/
      (∑ s ∈ Finset.range p, (mu n^(k+1))^s - ∑ s ∈ Finset.range p, (cexp (-2*(θ:ℂ)*I))^s
        + (τ:ℂ)*((mu n^(k+1))^p - (cexp (-2*(θ:ℂ)*I))^p))).im := by
    intro k
    unfold coeff
    rw [hF, hF, ← hp, mul_comm p (k+1), pow_mul, pow_one, ← m1,
      show Real.pi*(p:ℝ)/n = p*θ by rw [hθ]; ring]
  have e1 : (p:ℝ)*(θ+j*θ)-p*θ = p*(j*θ) := by ring
  have e2 : (p:ℝ)*(θ-j*θ)-p*θ = -(p*(j*θ)) := by ring
  have e3 : Real.sin (p*(θ+j*θ))
      = Real.sin (p*θ)*Real.cos (p*(j*θ)) + Real.cos (p*θ)*Real.sin (p*(j*θ)) := by
    rw [mul_add, Real.sin_add]
  have e4 : Real.sin (p*(θ-j*θ))
      = Real.sin (p*θ)*Real.cos (p*(j*θ)) - Real.cos (p*θ)*Real.sin (p*(j*θ)) := by
    rw [mul_sub, Real.sin_sub]
  have q1 := quot θ (θ+j*θ) τ p sθ.ne' sp (1-2*τ) _ _ _ _ rfl rfl rfl rfl rfl
  have q2 := quot θ (θ-j*θ) τ p sθ.ne' sm (1-2*τ) _ _ _ _ rfl rfl rfl rfl rfl
  rw [e1, e3] at q1
  rw [e2, e4, Real.sin_neg, Real.cos_neg] at q2
  have hT2 : Real.sin (p*θ)*(Real.cos θ/Real.sin θ)*(1-2*τ) ≤ Real.cos (p*θ) := by
    unfold tauStar at hτ1
    rw [← hp, ← hθ, show Real.pi*(p:ℝ)/n = p*θ by rw [hθ]; ring,
      show Real.pi*(m:ℝ)/n = p*θ-θ by rw [hθ, hp]; push_cast; ring,
      div_le_iff₀ (by positivity), Real.sin_sub] at hτ1
    have : Real.sin (p*θ)*(Real.cos θ/Real.sin θ)*(1-2*τ)
      = Real.sin (p*θ)*Real.cos θ*(1-2*τ)/Real.sin θ := by ring
    rw [this, div_le_iff₀ sθ]
    linarith
  have key := pair n p j hn (by omega) (by omega) hj hjn θ hθ (1-2*τ) _ _ _ _ _ _ _ _ _ _
    rfl rfl rfl rfl rfl rfl rfl (by linarith) hT2 rfl rfl rfl
  rw [hco, hco, mp, mm, q1, q2]
  have hpos : 0 ≤ 2/(n:ℝ)*Real.sin (p*θ) := by positivity
  have := mul_nonneg hpos key
  have fin : ∀ A B B' : ℝ, B = B' → 0 ≤ 2/(n:ℝ)*Real.sin (p*θ)*(A+B) →
      2/(n:ℝ)*Real.sin (p*θ)*(-2*A) + 2/(n:ℝ)*Real.sin (p*θ)*(-2*B') ≤ 0 := by
    intro A B B' h h'
    rw [← h]; linarith
  refine fin _ _ _ ?_ this
  ring_nf
