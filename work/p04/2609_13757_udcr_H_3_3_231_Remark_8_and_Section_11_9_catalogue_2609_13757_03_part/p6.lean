
/-- The relation between the twists and the two gaps next to coordinate `i`. -/
def Nb (θ : Fin 3 → ℝ) (i : Fin 3) (y z : ℝ) : Prop :=
  (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ r, ∀ m, s3 m (θ (i+1) - θ i) = σ * fA y (m + r)) ∧
  (∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ r, ∀ m, s3 m (θ (i+2) - θ i) = σ * fB z (m + r))

lemma fin3_cov : ∀ i j : Fin 3, j = i ∨ j = i + 1 ∨ j = i + 2 := by decide

lemma fa1 : ∀ k r : Fin 3, k - (k + r - 1) + r = 1 := by decide
lemma fa2 : ∀ k r : Fin 3, k - (k + r - 2) + r = 2 := by decide
lemma fa3 : ∀ k m r : Fin 3, k - m + r = k + r - m := by decide
lemma fa4 : ∀ k m r : Fin 3, k - r - m + r = k - m := by decide

lemma sg_mul {a b : ℝ} (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) : a * b = 1 ∨ a * b = -1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp

lemma sg_sq {a : ℝ} (ha : a = 1 ∨ a = -1) : a * a = 1 := by
  rcases ha with rfl | rfl <;> simp

lemma sum3 (i : Fin 3) (f : Fin 3 → ℂ) : ∑ j, f j = f i + f (i+1) + f (i+2) := by
  rw [Fin.sum_univ_three]; fin_cases i <;> simp <;> ring

lemma ph_neg (t : ℝ) : ph (-t) * ph t = 1 := by
  rw [← ph_add]; simp [ph, Complex.ext_iff]

lemma W_seg (a b c : Fin 3) (hab : a ≠ b) (h : W c ∈ segment ℝ (W a) (W b)) : c = a ∨ c = b := by
  by_contra hc
  push Not at hc
  obtain ⟨s, t, hs, ht, hst, e⟩ := h
  have G : ∀ m x : Fin 3, (star (W m) * W x).re = if m = x then 1 else -1/2 := by
    intro m x
    fin_cases m <;> fin_cases x <;> simp [W, om] <;> nlinarith [sq3]
  have h1 := G c c
  have : (star (W c) * W c).re = s * (star (W c) * W a).re + t * (star (W c) * W b).re := by
    conv_lhs => rw [show star (W c) * W c = star (W c) * (s • W a + t • W b) by rw [e]]
    simp only [Complex.real_smul, Complex.mul_re, Complex.add_re,
      Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [this, G, G] at h1
  simp only [hc.1, hc.2, ite_true, ite_false] at h1
  linarith

/-- The relative displacement seen from triangle `i`. -/
lemma rel_re (θ ε : Fin 3 → ℝ) (i j : Fin 3) (b c m : Fin 3) :
    (star (W m) * (((ε i : ℂ) * ph (-θ i)) * ((ε j : ℂ) * ph (θ j) * (W b - W c)))).re
      = (ε i * ε j) * (star (W m) * (ph (θ j - θ i) * (W b - W c))).re := by
  have : ph (θ j - θ i) = ph (-θ i) * ph (θ j) := by rw [← ph_add]; congr 1; ring
  rw [this, ← Complex.re_ofReal_mul]
  congr 1
  push_cast; ring

lemma inc_fwd {θ ε : Fin 3 → ℝ} (hε : Sg ε) (i : Fin 3) {y z : ℝ} (hP : PG y z) (hN : Nb θ i y z)
    {a b w : Vt} (h0 : a i ≠ b i) (h1 : a (i+1) = b (i+1)) (h2 : a (i+2) = b (i+2))
    (hwa : w ≠ a) (hwb : w ≠ b) : Q θ ε w ∉ segment ℝ (Q θ ε a) (Q θ ε b) := by
  intro hmem
  have hS := s1half
  have h3 : 0 < √3 := by positivity
  have F := facts hP
  obtain ⟨⟨σ1, hσ1, r1, hA⟩, ⟨σ2, hσ2, r2, hB⟩⟩ := hN
  set V : ℂ := (ε i : ℂ) * ph (-θ i) with hV
  set τ : ℂ := V * ((ε (i+1) : ℂ) * ph (θ (i+1)) * (W (w (i+1)) - W (a (i+1))))
    + V * ((ε (i+2) : ℂ) * ph (θ (i+2)) * (W (w (i+2)) - W (a (i+2)))) with hτ
  have VU : V * ((ε i : ℂ) * ph (θ i)) = 1 := by
    have e1 : (ε i : ℂ) * ε i = 1 := by exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) (sg_sq (hε i))
    calc V * ((ε i : ℂ) * ph (θ i)) = ((ε i : ℂ) * ε i) * (ph (-θ i) * ph (θ i)) := by rw [hV]; ring
      _ = 1 := by rw [e1, ph_neg, one_mul]
  have hseg : W (w i) + τ ∈ segment ℝ (W (a i)) (W (b i)) := by
    obtain ⟨s, t, hs, ht, hst, e⟩ := hmem
    refine ⟨s, t, hs, ht, hst, ?_⟩
    unfold Q at e
    rw [sum3 i, sum3 i, sum3 i] at e
    simp only [Complex.real_smul] at e ⊢
    rw [← h1, ← h2] at e
    have hst' : (s : ℂ) + t = 1 := by exact_mod_cast hst
    have e' := congrArg (fun x => V * x) e
    rw [hτ]
    linear_combination e' - (s * W (a i) + t * W (b i) - W (w i)) * VU
      - V * ((ε (i+1) : ℂ) * ph (θ (i+1)) * W (a (i+1)) + (ε (i+2) : ℂ) * ph (θ (i+2)) * W (a (i+2))) * hst'
  obtain ⟨bd, m0, hm0⟩ := seg_fwd _ _ _ h0 _ hseg
  have eF : ∀ m, (star (W m) * τ).re =
      (ε i * ε (i+1)) * (star (W m) * (ph (θ (i+1) - θ i) * (W (w (i+1)) - W (a (i+1))))).re +
      (ε i * ε (i+2)) * (star (W m) * (ph (θ (i+2) - θ i) * (W (w (i+2)) - W (a (i+2))))).re := by
    intro m
    rw [hτ, mul_add, Complex.add_re, rel_re, rel_re]
  have s33 : √3 * (√3 / 2) = 3 / 2 := by linarith [sq3]
  by_cases c1 : w (i+1) = a (i+1)
  · by_cases c2 : w (i+2) = a (i+2)
    · have : τ = 0 := by rw [hτ, c1, c2]; ring
      rw [this, add_zero] at hseg
      have cov : ∀ j, j = i ∨ j = i + 1 ∨ j = i + 2 := fin3_cov i
      rcases W_seg _ _ _ h0 hseg with h | h
      · exact hwa (funext fun j => by rcases cov j with rfl | rfl | rfl <;> assumption)
      · exact hwb (funext fun j => by
          rcases cov j with rfl | rfl | rfl
          · exact h
          · exact c1.trans h1
          · exact c2.trans h2)
    · obtain ⟨σ, hσ, k, hD⟩ := D_gen _ _ c2
      have b1 := bd (k + r2 - 1)
      rw [eF, c1, sub_self, mul_zero, mul_zero, Complex.zero_re, mul_zero, zero_add, hD, hB,
        fa1] at b1
      have hs := sg_mul (sg_mul (hε i) (hε (i+2))) (sg_mul hσ hσ2)
      rw [show ε i * ε (i+2) * (√3 * (σ * (σ2 * fB z 1)))
        = √3 * ((ε i * ε (i+2) * (σ * σ2)) * fB z 1) by ring, ← s33] at b1
      have : fB z 1 = Real.sin z + Real.sin (Real.pi/3 - z) := rfl
      rw [this] at b1
      have f1 := F.z2
      rcases hs with hs | hs <;> rw [hs, abs_le] at b1 <;> nlinarith [b1.1, b1.2]
  · obtain ⟨σ, hσ, k, hD⟩ := D_gen _ _ c1
    have hs := sg_mul (sg_mul (hε i) (hε (i+1))) (sg_mul hσ hσ1)
    by_cases c2 : w (i+2) = a (i+2)
    · have b1 := bd (k + r1 - 2)
      rw [eF, c2, sub_self, mul_zero, mul_zero, Complex.zero_re, mul_zero, add_zero, hD, hA,
        fa2] at b1
      rw [show ε i * ε (i+1) * (√3 * (σ * (σ1 * fA y 2)))
        = √3 * ((ε i * ε (i+1) * (σ * σ1)) * fA y 2) by ring, ← s33] at b1
      have : fA y 2 = -(Real.sin y + Real.sin (Real.pi/3 - y)) := rfl
      rw [this] at b1
      have f1 := F.y2
      rcases hs with hs | hs <;> rw [hs, abs_le] at b1 <;> nlinarith [b1.1, b1.2]
    · obtain ⟨σ', hσ', k', hD'⟩ := D_gen _ _ c2
      have hs' := sg_mul (sg_mul (hε i) (hε (i+2))) (sg_mul hσ' hσ2)
      have eG : ∀ m, (star (W m) * τ).re = √3 * ((ε i * ε (i+1) * (σ * σ1)) * fA y (k + r1 - m)
          + (ε i * ε (i+2) * (σ' * σ2)) * fB z (k' + r2 - m)) := by
        intro m
        rw [eF, hD, hD', hA, hB, fa3 k m r1,
          fa3 k' m r2]
        ring
      refine core F _ _ hs hs' (k + r1) (k' + r2) (fun m => ?_) ⟨m0, ?_⟩
      · have := bd m
        rw [eG, ← s33, abs_mul, abs_of_pos h3] at this
        exact le_of_mul_le_mul_left this h3
      · rw [eG] at hm0
        rcases hm0 with h | h
        · left; exact (mul_eq_zero.1 h).resolve_left h3.ne'
        · right
          rw [← s33, ← mul_neg] at h
          exact mul_left_cancel₀ h3.ne' h

lemma inc_bwd {θ ε : Fin 3 → ℝ} (hε : Sg ε) (i : Fin 3) {y z : ℝ} (hN : Nb θ i y z)
    (hI : NI (Q θ ε)) (σ σ' : ℝ) (hσ : σ = 1 ∨ σ = -1) (hσ' : σ' = 1 ∨ σ' = -1) (k k' : Fin 3)
    (f : Fin 3 → ℝ) (hf : ∀ m, f m = σ * fA y (k - m) + σ' * fB z (k' - m))
    (hn : f 0 ^ 2 + f 1 ^ 2 + f 2 ^ 2 < 3/2) (m : Fin 3) : f m ≠ 0 ∧ f m ≠ -(√3/2) := by
  rw [← not_or]
  intro hbad
  obtain ⟨⟨σ1, hσ1, r1, hA⟩, ⟨σ2, hσ2, r2, hB⟩⟩ := hN
  have s33 : √3 * (√3 / 2) = 3 / 2 := by linarith [sq3]
  obtain ⟨b1, c1, hbc1, hD1⟩ := D_pos (ε i * ε (i+1) * (σ * σ1))
    (sg_mul (sg_mul (hε i) (hε _)) (sg_mul hσ hσ1)) (k - r1)
  obtain ⟨b2, c2, hbc2, hD2⟩ := D_pos (ε i * ε (i+2) * (σ' * σ2))
    (sg_mul (sg_mul (hε i) (hε _)) (sg_mul hσ' hσ2)) (k' - r2)
  set V : ℂ := (ε i : ℂ) * ph (-θ i) with hV
  set τ : ℂ := V * ((ε (i+1) : ℂ) * ph (θ (i+1)) * (W b1 - W c1))
    + V * ((ε (i+2) : ℂ) * ph (θ (i+2)) * (W b2 - W c2)) with hτ
  have UV : ((ε i : ℂ) * ph (θ i)) * V = 1 := by
    have e1 : (ε i : ℂ) * ε i = 1 := by exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) (sg_sq (hε i))
    calc ((ε i : ℂ) * ph (θ i)) * V = ((ε i : ℂ) * ε i) * (ph (-θ i) * ph (θ i)) := by rw [hV]; ring
      _ = 1 := by rw [e1, ph_neg, one_mul]
  have eF : ∀ m, (star (W m) * τ).re = √3 * f m := by
    intro m
    rw [hτ, mul_add, Complex.add_re, rel_re, rel_re, hD1, hD2, hA, hB, hf,
      fa4 k m r1, fa4 k' m r2]
    have e0 := sg_sq (hε i)
    have e1 := sg_sq (hε (i+1))
    have e2 := sg_sq (hε (i+2))
    have e3 := sg_sq hσ1
    have e4 := sg_sq hσ2
    have x1 : (ε i * ε (i+1)) * (ε i * ε (i+1) * (σ * σ1)) * σ1 = σ := by
      calc _ = (ε i * ε i) * (ε (i+1) * ε (i+1)) * (σ1 * σ1) * σ := by ring
        _ = σ := by rw [e0, e1, e3]; ring
    have x2 : (ε i * ε (i+2)) * (ε i * ε (i+2) * (σ' * σ2)) * σ2 = σ' := by
      calc _ = (ε i * ε i) * (ε (i+2) * ε (i+2)) * (σ2 * σ2) * σ' := by ring
        _ = σ' := by rw [e0, e2, e4]; ring
    linear_combination √3 * fA y (k - m) * x1 + √3 * fB z (k' - m) * x2
  have nrm : τ.re ^ 2 + τ.im ^ 2 < 3 := by
    have g0 := eF 0
    have g1 := eF 1
    have g2 := eF 2
    simp [W, om] at g0 g1 g2
    have : (√3 * f 0) ^ 2 + (√3 * f 1) ^ 2 + (√3 * f 2) ^ 2 = 3/2 * (τ.re ^ 2 + τ.im ^ 2) := by
      rw [← g0, ← g1, ← g2]; ring_nf
      rw [Real.sq_sqrt (by norm_num)]; ring
    have e : (√3 * f 0) ^ 2 + (√3 * f 1) ^ 2 + (√3 * f 2) ^ 2
        = 3 * (f 0 ^ 2 + f 1 ^ 2 + f 2 ^ 2) := by
      linear_combination (f 0 ^ 2 + f 1 ^ 2 + f 2 ^ 2) * sq3
    linarith
  obtain ⟨a, b, c, hab, s, t, hs, ht, hst, e⟩ := seg_bwd τ nrm m (by
    rw [eF]
    rcases hbad with h | h
    · left; rw [h, mul_zero]
    · right; rw [h, mul_neg, s33])
  have n1 : i + 1 ≠ i := (by decide : ∀ i : Fin 3, i + 1 ≠ i) i
  have n2 : i + 2 ≠ i := (by decide : ∀ i : Fin 3, i + 2 ≠ i) i
  have n3 : i + 2 ≠ i + 1 := (by decide : ∀ i : Fin 3, i + 2 ≠ i + 1) i
  let vt : Fin 3 → Fin 3 → Fin 3 → Vt := fun p q r j => if j = i then p else if j = i + 1 then q else r
  have v0 : ∀ p q r, vt p q r i = p := fun p q r => by simp [vt]
  have v1 : ∀ p q r, vt p q r (i+1) = q := fun p q r => by simp [vt]
  have v2 : ∀ p q r, vt p q r (i+2) = r := fun p q r => by simp [vt]
  refine hI (vt a c1 c2) (vt b c1 c2) (vt c b1 b2) ?_ ?_ ?_ ⟨s, t, hs, ht, hst, ?_⟩
  · show hammingDist _ _ = 1
    unfold hammingDist
    rw [Finset.card_eq_one]
    refine ⟨i, ?_⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h; by_contra hj; exact h (by simp [vt, hj])
    · rintro rfl; rw [v0, v0]; exact hab
  · intro h; have := congrFun h (i+1); rw [v1, v1] at this; exact hbc1 this
  · intro h; have := congrFun h (i+1); rw [v1, v1] at this; exact hbc1 this
  · unfold Q
    rw [sum3 i, sum3 i, sum3 i]
    simp only [v0, v1, v2, Complex.real_smul] at e ⊢
    have hst' : (s : ℂ) + t = 1 := by exact_mod_cast hst
    rw [hτ] at e
    linear_combination ((ε i : ℂ) * ph (θ i)) * e
      + ((ε (i+1) : ℂ) * ph (θ (i+1)) * W c1 + (ε (i+2) : ℂ) * ph (θ (i+2)) * W c2) * hst'
      + ((ε (i+1) : ℂ) * ph (θ (i+1)) * (W b1 - W c1) + (ε (i+2) : ℂ) * ph (θ (i+2)) * (W b2 - W c2)) * UV
