/-! ### Part 2: products over roots of unity -/

lemma geom_prod {q : ℕ} {ζ : ℂ} (h : IsPrimitiveRoot ζ (q + 1)) :
    ∑ i ∈ Finset.range (q + 1), (X : ℂ[X]) ^ i = ∏ k ∈ Finset.range q, (X - C (ζ ^ (k + 1))) := by
  have h1 : (X : ℂ[X]) ^ (q + 1) - 1 = ∏ k ∈ Finset.range (q + 1), (X - C (ζ ^ k)) := by
    have h2 := X_pow_sub_C_eq_prod h (Nat.succ_pos q) (one_pow (q + 1))
    simpa using h2
  have h3 : (X - 1 : ℂ[X]) ≠ 0 := by simpa using X_sub_C_ne_zero (1 : ℂ)
  refine mul_right_cancel₀ h3 ?_
  rw [geom_sum_mul, h1, Finset.prod_range_succ']
  simp

lemma geom_eval {q : ℕ} {ζ : ℂ} (h : IsPrimitiveRoot ζ (q + 1)) (x : ℂ) :
    ∑ i ∈ Finset.range (q + 1), x ^ i = ∏ k ∈ Finset.range q, (x - ζ ^ (k + 1)) := by
  have := congrArg (eval x) (geom_prod h)
  simpa [eval_geom_sum, eval_prod] using this

/-- homogeneous geometric sum by recurrence -/
def hs (a b : ℂ) : ℕ → ℂ
  | 0 => 0
  | (n + 1) => a * hs a b n + b ^ n

lemma hs_sub (a b : ℂ) (n : ℕ) : hs a b n * (a - b) = a ^ n - b ^ n := by
  induction n with
  | zero => simp [hs]
  | succ n ih => rw [hs]; linear_combination a * ih

lemma hs_hom (a b : ℂ) (n : ℕ) : hs (a * b) b (n + 1) = b ^ n * ∑ i ∈ Finset.range (n + 1), a ^ i := by
  induction n with
  | zero => simp [hs]
  | succ n ih =>
    rw [hs, ih, Finset.sum_range_succ' _ (n + 1)]
    have : ∑ k ∈ Finset.range (n + 1), a ^ (k + 1) = a * ∑ k ∈ Finset.range (n + 1), a ^ k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]; ring

lemma hs_prod {q : ℕ} {ζ : ℂ} (h : IsPrimitiveRoot ζ (q + 1)) (a b : ℂ) (hb : b ≠ 0) :
    hs a b (q + 1) = ∏ k ∈ Finset.range q, (a - ζ ^ (k + 1) * b) := by
  have h1 := hs_hom (a / b) b q
  rw [div_mul_cancel₀ a hb, geom_eval h] at h1
  rw [h1]
  have : b ^ q = ∏ _k ∈ Finset.range q, b := by simp
  rw [this, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  field_simp

lemma hs_rec (a b : ℂ) (n : ℕ) :
    hs a b (n + 2) = (a + b) * hs a b (n + 1) - a * b * hs a b n := by
  rw [hs, hs]; ring

lemma hs_inv (a b : ℂ) (n : ℕ) : hs a b (n + 1) ^ 2 - (a + b) * hs a b (n + 1) * hs a b n
    + a * b * hs a b n ^ 2 = (a * b) ^ n := by
  induction n with
  | zero => simp [hs]
  | succ n ih => rw [hs_rec]; linear_combination (a * b) * ih

lemma A_eval (c : ℝ) (a b y : ℂ) (h1 : a * b = y) (h2 : a ^ 2 + b ^ 2 = y ^ 2 + c * y + 1) (n : ℕ) :
    aeval y (A c n) = hs a b n ^ 2 ∧ aeval y (A c (n + 1)) = hs a b (n + 1) ^ 2 := by
  induction n with
  | zero => simp [A, hs]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    rw [A, map_add, map_sub, map_mul, map_mul, ih.1, ih.2, hs_rec]
    have h3 := hs_inv a b n
    simp only [map_add, map_mul, map_pow, aeval_X, map_one, aeval_C, map_ofNat,
      Complex.coe_algebraMap]
    rw [← h2, ← h1]
    linear_combination (-2 * (a * b)) * h3

lemma A_prod (c : ℝ) {q : ℕ} {ζ : ℂ} (h : IsPrimitiveRoot ζ (q + 1)) (y : ℂ) (hy : y ≠ 0) :
    aeval y (A c (q + 1)) =
      ∏ k ∈ Finset.range q, (y ^ 2 + (c - ζ ^ (k + 1) - (ζ ^ (k + 1))⁻¹) * y + 1) := by
  obtain ⟨σ, hσ⟩ := IsAlgClosed.exists_pow_nat_eq (y ^ 2 + c * y + 1 + 2 * y) two_pos
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (σ ^ 2 - 4 * y) two_pos
  have e1 : (σ + d) / 2 * ((σ - d) / 2) = y := by linear_combination (-1 / 4 : ℂ) * hd
  have e2 : ((σ + d) / 2) ^ 2 + ((σ - d) / 2) ^ 2 = y ^ 2 + c * y + 1 := by
    linear_combination (1 / 2 : ℂ) * hd + hσ
  generalize (σ + d) / 2 = a at e1 e2
  generalize (σ - d) / 2 = b at e1 e2
  have hb : b ≠ 0 := by rintro rfl; exact hy (by simpa using e1.symm)
  rw [(A_eval c a b y e1 e2 q).2, sq]
  nth_rw 1 [hs_prod h a b hb]
  rw [hs_prod h.inv a b hb, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hz : ζ ^ (k + 1) ≠ 0 := pow_ne_zero _ (h.ne_zero (by omega))
  rw [inv_pow]
  have : ζ ^ (k + 1) * (ζ ^ (k + 1))⁻¹ = 1 := mul_inv_cancel₀ hz
  rw [← e1] at e2 ⊢
  linear_combination e2 + b ^ 2 * this

/-! ### Part 3: the Chebyshev-type factorisation in `p` -/

/-- `pr 0 k` and `pr 1 k` are the Chebyshev-type polynomials of the even and odd strand number. -/
noncomputable def pr (e : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X + C e
  | (n + 2) => X * pr e (n + 1) - pr e n

lemma pr_cos (e θ : ℝ) (n : ℕ) :
    ((pr e n).eval (2 * Real.cos θ) * Real.sin θ = Real.sin ((n + 1) * θ) + e * Real.sin (n * θ)) ∧
    ((pr e (n + 1)).eval (2 * Real.cos θ) * Real.sin θ =
      Real.sin ((n + 2) * θ) + e * Real.sin ((n + 1) * θ)) := by
  induction n with
  | zero =>
    constructor
    · simp [pr]
    · simp only [pr, eval_add, eval_X, eval_C, Nat.cast_zero, zero_add, one_mul, Real.sin_two_mul]
      ring
  | succ n ih =>
    refine ⟨?_, ?_⟩
    · rw [ih.2]; push_cast; ring_nf
    · rw [pr, eval_sub, eval_mul, eval_X]
      have a1 : Real.sin ((n + 3) * θ) = 2 * Real.cos θ * Real.sin ((n + 2) * θ)
          - Real.sin ((n + 1) * θ) := by
        rw [show ((n : ℝ) + 3) * θ = (n + 2) * θ + θ by ring,
          show ((n : ℝ) + 1) * θ = (n + 2) * θ - θ by ring, Real.sin_add, Real.sin_sub]; ring
      have a2 : Real.sin ((n + 2) * θ) = 2 * Real.cos θ * Real.sin ((n + 1) * θ)
          - Real.sin (n * θ) := by
        rw [show ((n : ℝ) + 2) * θ = (n + 1) * θ + θ by ring,
          show ((n : ℝ)) * θ = (n + 1) * θ - θ by ring, Real.sin_add, Real.sin_sub]; ring
      push_cast
      rw [show (n : ℝ) + 1 + 2 = n + 3 by ring, show (n : ℝ) + 1 + 1 = n + 2 by ring]
      linear_combination 2 * Real.cos θ * ih.2 - ih.1 - a1 - e * a2

lemma pr_monic (e : ℝ) (n : ℕ) : ((pr e n).Monic ∧ (pr e n).natDegree = n) ∧
    ((pr e (n + 1)).Monic ∧ (pr e (n + 1)).natDegree = n + 1) := by
  induction n with
  | zero => exact ⟨⟨monic_one, natDegree_one⟩, ⟨monic_X_add_C e, natDegree_X_add_C e⟩⟩
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    obtain ⟨⟨m1, d1⟩, ⟨m2, d2⟩⟩ := ih
    have m3 : (X * pr e (n + 1)).Monic := monic_X.mul m2
    have d3 : (X * pr e (n + 1)).natDegree = n + 1 + 1 := by
      rw [monic_X.natDegree_mul m2, d2, natDegree_X]; ring
    have hlt : (pr e n).degree < (X * pr e (n + 1)).degree := by
      apply degree_lt_degree; omega
    rw [pr]
    exact ⟨m3.sub_of_left hlt, by rw [natDegree_sub_eq_left_of_natDegree_lt (by omega), d3]⟩

lemma pr_factor (e : ℝ) (he : e = 0 ∨ e = 1) (k : ℕ) : ∃ r : ℕ → ℝ, (∀ j, 0 ≤ r j) ∧
    pr e k = ∏ j ∈ Finset.range k, (X - C (r j - 2)) := by
  set θ : ℕ → ℝ := fun j => 2 * Real.pi * (j + 1) / (2 * k + 2 - e) with hθ
  have hpos : (0 : ℝ) < 2 * k + 2 - e := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rcases he with rfl | rfl <;> linarith
  have hrange : ∀ j < k, 0 < θ j ∧ θ j < Real.pi := fun j hj => by
    have hj' : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have := Real.pi_pos
    refine ⟨by simp only [hθ]; positivity, ?_⟩
    simp only [hθ]
    rw [div_lt_iff₀ hpos]
    have : e ≤ 1 := by rcases he with rfl | rfl <;> norm_num
    nlinarith
  refine ⟨fun j => 2 + 2 * Real.cos (θ j), fun j => by linarith [Real.neg_one_le_cos (θ j)], ?_⟩
  have hinj : Set.InjOn (fun j => 2 * Real.cos (θ j)) (Finset.range k : Set ℕ) := by
    intro i hi j hj hij
    have hi' := hrange i (by simpa using hi)
    have hj' := hrange j (by simpa using hj)
    have h1 : θ i = θ j := Real.injOn_cos ⟨hi'.1.le, hi'.2.le⟩ ⟨hj'.1.le, hj'.2.le⟩
      (by simpa using hij)
    simp only [hθ] at h1
    rw [div_left_inj₀ hpos.ne'] at h1
    have h2 : (i : ℝ) + 1 = j + 1 := mul_left_cancel₀ (by positivity) h1
    exact_mod_cast add_right_cancel h2
  have hcard : ((Finset.range k).image fun j => 2 * Real.cos (θ j)).card = k := by
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hm : (∏ j ∈ Finset.range k, (X - C (2 + 2 * Real.cos (θ j) - 2))).Monic :=
    monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _
  have hd : (∏ j ∈ Finset.range k, (X - C (2 + 2 * Real.cos (θ j) - 2))).natDegree = k := by
    rw [natDegree_prod_of_monic _ _ fun j _ => monic_X_sub_C _]
    simp only [natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  obtain ⟨⟨m1, d1⟩, -⟩ := pr_monic e k
  refine eq_of_degree_sub_lt_of_eval_finset_eq
    ((Finset.range k).image fun j => 2 * Real.cos (θ j)) ?_ ?_
  · rw [hcard]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [pr]
    · have : (pr e k).degree = k := by rw [degree_eq_natDegree m1.ne_zero, d1]
      rw [← this]
      refine degree_sub_lt_left ?_ m1.ne_zero ?_
      · rw [this, degree_eq_natDegree hm.ne_zero, hd]
      · rw [m1.leadingCoeff, hm.leadingCoeff]
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hx
    have hj' : j < k := by simpa using hj
    have hR : eval (2 * Real.cos (θ j)) (∏ j ∈ Finset.range k, (X - C (2 + 2 * Real.cos (θ j) - 2)))
        = 0 := by
      rw [eval_prod]; exact Finset.prod_eq_zero hj (by simp)
    rw [hR]
    have hs : Real.sin (θ j) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (hrange j hj').1 (hrange j hj').2).ne'
    have h1 := (pr_cos e (θ j) k).1
    have h2 : (2 * k + 2 - e) * θ j = 2 * Real.pi * (j + 1) := by
      simp only [hθ]; exact mul_div_cancel₀ _ hpos.ne'
    have h3 : Real.sin ((k + 1) * θ j) + e * Real.sin (k * θ j) = 0 := by
      rcases he with rfl | rfl
      · have : (k + 1) * θ j = ((j + 1 : ℕ) : ℝ) * Real.pi := by push_cast; linarith
        rw [this, Real.sin_nat_mul_pi]; ring
      · have : (k + 1) * θ j = ((j + 1 : ℕ) : ℝ) * (2 * Real.pi) - k * θ j := by
          push_cast; linarith
        rw [this, Real.sin_nat_mul_two_pi_sub]; ring
    rw [h3] at h1
    exact (mul_eq_zero.1 h1).resolve_right hs

