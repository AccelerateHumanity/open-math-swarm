lemma sublevel (u v m η : ℝ) (hm : 0 < m) (h : m ^ 2 ≤ u ^ 2 + v ^ 2) :
    volume {θ ∈ Set.Icc 0 Real.pi | |u * Real.cos θ + v * Real.sin θ| ≤ η} ≤
      ENNReal.ofReal (4 * Real.pi * η / m) := by
  have hπ := Real.pi_pos
  set z : ℂ := ⟨v, u⟩ with hz
  set φ := Complex.arg z with hφ
  set r := ‖z‖ with hr
  have hrr : r ^ 2 = v ^ 2 + u ^ 2 := by
    rw [hr, Complex.sq_norm, Complex.normSq_apply]; simp [hz, sq]
  have hmr : m ≤ r := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [hrr]; linarith
  have hv : r * Real.cos φ = v := Complex.norm_mul_cos_arg z
  have hu : r * Real.sin φ = u := Complex.norm_mul_sin_arg z
  have hsub : {θ ∈ Set.Icc 0 Real.pi | |u * Real.cos θ + v * Real.sin θ| ≤ η} ⊆
      ⋃ j ∈ Finset.Icc (-1 : ℤ) 2, Set.Icc (j * Real.pi - φ - Real.pi / 2 * (η / m))
        (j * Real.pi - φ + Real.pi / 2 * (η / m)) := by
    rintro θ ⟨⟨h0, h1⟩, h2⟩
    have e : u * Real.cos θ + v * Real.sin θ = r * Real.sin (θ + φ) := by
      rw [Real.sin_add, ← hu, ← hv]; ring
    rw [e, abs_mul, abs_of_nonneg (norm_nonneg _)] at h2
    have h3 : |Real.sin (θ + φ)| ≤ η / m := by
      rw [le_div_iff₀ hm]
      nlinarith [abs_nonneg (Real.sin (θ + φ))]
    set j := round ((θ + φ) / Real.pi) with hj
    have a1 := abs_sub_round ((θ + φ) / Real.pi)
    rw [← hj] at a1
    have a2 : |θ + φ - j * Real.pi| ≤ Real.pi / 2 := by
      rw [show θ + φ - j * Real.pi = ((θ + φ) / Real.pi - j) * Real.pi by field_simp, abs_mul,
        abs_of_pos hπ]
      nlinarith
    have a3 := Real.mul_abs_le_abs_sin a2
    rw [Real.sin_sub_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul] at a3
    have a4 : |θ + φ - j * Real.pi| ≤ Real.pi / 2 * (η / m) := by
      have : |θ + φ - j * Real.pi| = Real.pi / 2 * (2 / Real.pi * |θ + φ - j * Real.pi|) := by
        field_simp
      rw [this]
      gcongr
      exact a3.trans h3
    have p1 := Complex.neg_pi_lt_arg z
    have p2 := Complex.arg_le_pi z
    rw [← hφ] at p1 p2
    rw [abs_le] at a2 a4
    have j1 : (-2 : ℝ) < j := by
      by_contra hh
      have := mul_le_mul_of_nonneg_right (not_lt.1 hh) hπ.le
      linarith [a2.1, a2.2]
    have j2 : (j : ℝ) < 3 := by
      by_contra hh
      have := mul_le_mul_of_nonneg_right (not_lt.1 hh) hπ.le
      linarith [a2.1, a2.2]
    have j3 : -2 < j := by exact_mod_cast j1
    have j4 : j < 3 := by exact_mod_cast j2
    refine Set.mem_biUnion (x := j) (by simp; omega) ⟨by linarith [a4.1], by linarith [a4.2]⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  have : ∀ j ∈ Finset.Icc (-1 : ℤ) 2, volume (Set.Icc (j * Real.pi - φ - Real.pi / 2 * (η / m))
        (j * Real.pi - φ + Real.pi / 2 * (η / m))) = ENNReal.ofReal (Real.pi * (η / m)) := by
    intro j _
    rw [Real.volume_Icc]; congr 1; ring
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
  have hc : (Finset.Icc (-1 : ℤ) 2).card = 4 := by decide
  rw [hc, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  refine le_of_eq ?_
  congr 1; push_cast; ring

/-- constant in the measure bound for non-generic directions -/
noncomputable def Cb (ν : ℕ) : ℝ :=
  (4 * ν ^ 2 + 1) ^ 2 * (4 * Real.pi + 128 * Real.pi * ν ^ 2)

lemma low_abs (w t a N : ℤ) (hN : 1 ≤ N) (hw : 1 ≤ w) (ha : |a| ≤ 2 * N) (h : w * t + a ≠ 0) :
    w * |t| ≤ 4 * N * |w * t + a| := by
  have h1 : 1 ≤ |w * t + a| := Int.one_le_abs h
  have h2 : w * |t| ≤ |w * t + a| + 2 * N := by
    calc w * |t| = |w * t| := by rw [abs_mul, abs_of_pos (by linarith : 0 < w)]
      _ = |(w * t + a) - a| := by rw [add_sub_cancel_right]
      _ ≤ _ := (abs_sub _ _).trans (by linarith)
  nlinarith

lemma bad (k l ν : ℕ) (hk : 2 ≤ k) (hl : 0 < l) (hν : 1 ≤ ν) (η : ℝ) (hη : 0 < η) :
    volume {θ ∈ Set.Icc 0 Real.pi | ¬ Gen k l ν η (Real.cos θ) (Real.sin θ)} ≤
      ENNReal.ofReal (Cb ν * η) := by
  have hπ := Real.pi_pos
  set N : ℤ := (ν : ℤ) ^ 2 with hN
  have hN1 : 1 ≤ N := by rw [hN]; have : (1 : ℤ) ≤ ν := by exact_mod_cast hν
                         nlinarith
  have hNr : (1 : ℝ) ≤ (ν : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hν)
  set w : ℤ := (k : ℤ) * l ^ 2 with hw
  have hwk : (k : ℤ) ≤ w := by
    rw [hw]
    have : (1 : ℤ) ≤ (l : ℤ) ^ 2 := one_le_pow₀ (by exact_mod_cast hl)
    nlinarith
  have hw1 : 1 ≤ w := by linarith [(by exact_mod_cast hk : (2 : ℤ) ≤ k)]
  have hw1r : (1 : ℝ) ≤ w := by exact_mod_cast hw1
  have hwkr : (k : ℝ) ≤ w := by exact_mod_cast hwk
  let Z : (ℤ × ℤ) → (ℤ × ℤ) → Set ℝ := fun q p => {θ ∈ Set.Icc 0 Real.pi |
    ¬ (w * p.1 + q.1 = 0 ∧ w * p.2 + q.2 = 0) ∧
    |((w * p.1 + q.1 : ℤ) : ℝ) * Real.cos θ + ((w * p.2 + q.2 : ℤ) : ℝ) * Real.sin θ| ≤ η}
  set Q := Finset.Icc (-(2 * N)) (2 * N) ×ˢ Finset.Icc (-(2 * N)) (2 * N) with hQ
  have hsub : {θ ∈ Set.Icc 0 Real.pi | ¬ Gen k l ν η (Real.cos θ) (Real.sin θ)} ⊆
      ⋃ q ∈ Q, ⋃ j ∈ Finset.range k, ⋃ p ∈ (Finset.box j : Finset (ℤ × ℤ)), Z q p := by
    rintro θ ⟨h0, h1⟩
    unfold Gen at h1
    push Not at h1
    obtain ⟨a, b, α, β, ha, hb, hα, hβ, h2, h3⟩ := h1
    simp only [Set.mem_iUnion]
    refine ⟨(α, β), Finset.mem_product.2 ⟨Finset.mem_Icc.2 (abs_le.1 hα),
      Finset.mem_Icc.2 (abs_le.1 hβ)⟩, max a.natAbs b.natAbs, ?_, (a, b), Int.mem_box.2 rfl, h0, ?_, h3⟩
    · have a1 := Int.abs_eq_natAbs a
      have b1 := Int.abs_eq_natAbs b
      rw [Finset.mem_range, max_lt_iff]; constructor <;> omega
    · rintro ⟨h4, h5⟩; exact h2 h4 h5
  have hZ0 : ∀ q p, volume (Z q p) ≤ ENNReal.ofReal (4 * Real.pi * η) := by
    intro q p
    by_cases h : w * p.1 + q.1 = 0 ∧ w * p.2 + q.2 = 0
    · have : Z q p = ∅ := by ext θ; simp [Z, h]
      rw [this]; simp
    · refine (measure_mono (t := {θ ∈ Set.Icc 0 Real.pi | |((w * p.1 + q.1 : ℤ) : ℝ) * Real.cos θ
        + ((w * p.2 + q.2 : ℤ) : ℝ) * Real.sin θ| ≤ η}) (fun θ (hθ : θ ∈ Z q p) => ⟨hθ.1, hθ.2.2⟩)).trans ?_
      refine (sublevel _ _ 1 η one_pos ?_).trans (by simp)
      have : 1 ≤ (w * p.1 + q.1) ^ 2 + (w * p.2 + q.2) ^ 2 := by
        rcases not_and_or.1 h with h | h
        · nlinarith [Int.one_le_abs h, sq_abs (w * p.1 + q.1), sq_nonneg (w * p.2 + q.2)]
        · nlinarith [Int.one_le_abs h, sq_abs (w * p.2 + q.2), sq_nonneg (w * p.1 + q.1)]
      have h2 : ((1 : ℤ) : ℝ) ≤ (((w * p.1 + q.1) ^ 2 + (w * p.2 + q.2) ^ 2 : ℤ) : ℝ) := by
        exact_mod_cast this
      push_cast at h2 ⊢; linarith
  have hZj : ∀ q ∈ Q, ∀ j : ℕ, j ≠ 0 → ∀ p ∈ (Finset.box j : Finset (ℤ × ℤ)),
      volume (Z q p) ≤ ENNReal.ofReal (16 * Real.pi * η * ν ^ 2 / (w * j)) := by
    intro q hq j hj p hp
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast Nat.pos_of_ne_zero hj
    by_cases h : w * p.1 + q.1 = 0 ∧ w * p.2 + q.2 = 0
    · have : Z q p = ∅ := by ext θ; simp [Z, h]
      rw [this]; simp
    · refine (measure_mono (t := {θ ∈ Set.Icc 0 Real.pi | |((w * p.1 + q.1 : ℤ) : ℝ) * Real.cos θ
        + ((w * p.2 + q.2 : ℤ) : ℝ) * Real.sin θ| ≤ η}) (fun θ (hθ : θ ∈ Z q p) => ⟨hθ.1, hθ.2.2⟩)).trans ?_
      refine (sublevel _ _ (w * j / (4 * ν ^ 2)) η (by positivity) ?_).trans
        (ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp; ring)))
      rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hq
      have q1 := abs_le.2 hq.1
      have q2 := abs_le.2 hq.2
      -- the coordinate with the largest absolute value
      have key : ∃ x : ℤ, w * j ≤ 4 * N * |x| ∧
          x ^ 2 ≤ (w * p.1 + q.1) ^ 2 + (w * p.2 + q.2) ^ 2 := by
        rw [Int.mem_box] at hp
        have one : ∀ (t a : ℤ), |a| ≤ 2 * N → t.natAbs = j → w * t + a = 0 → w * j ≤ 2 * N := by
          intro t a ha ht h0
          have : w * |t| = |a| := by
            rw [show a = -(w * t) by linarith, abs_neg, abs_mul, abs_of_pos (by linarith : 0 < w)]
          rw [Int.abs_eq_natAbs t, ht] at this
          linarith
        have two : ∀ (t a : ℤ), |a| ≤ 2 * N → t.natAbs = j → w * t + a ≠ 0 →
            w * j ≤ 4 * N * |w * t + a| := by
          intro t a ha ht h0
          have := low_abs w t a N hN1 hw1 ha h0
          rwa [Int.abs_eq_natAbs t, ht] at this
        have three : ∀ x : ℤ, x ≠ 0 → w * j ≤ 2 * N → w * j ≤ 4 * N * |x| := by
          intro x hx h1
          have := Int.one_le_abs hx
          nlinarith
        rcases max_choice p.1.natAbs p.2.natAbs with hm | hm
        · rw [hm] at hp
          by_cases h1 : w * p.1 + q.1 = 0
          · have h2 : w * p.2 + q.2 ≠ 0 := fun h2 => h ⟨h1, h2⟩
            exact ⟨_, three _ h2 (one _ _ q1 hp h1), by nlinarith [sq_nonneg (w * p.1 + q.1)]⟩
          · exact ⟨_, two _ _ q1 hp h1, by nlinarith [sq_nonneg (w * p.2 + q.2)]⟩
        · rw [hm] at hp
          by_cases h1 : w * p.2 + q.2 = 0
          · have h2 : w * p.1 + q.1 ≠ 0 := fun h2 => h ⟨h2, h1⟩
            exact ⟨_, three _ h2 (one _ _ q2 hp h1), by nlinarith [sq_nonneg (w * p.2 + q.2)]⟩
          · exact ⟨_, two _ _ q2 hp h1, by nlinarith [sq_nonneg (w * p.1 + q.1)]⟩
      obtain ⟨x, hx1, hx2⟩ := key
      have hx1r : (w : ℝ) * j ≤ 4 * ν ^ 2 * |(x : ℝ)| := by
        have : ((w * j : ℤ) : ℝ) ≤ ((4 * N * |x| : ℤ) : ℝ) := by exact_mod_cast hx1
        rw [hN] at this; push_cast at this; exact this
      have hx2r : (x : ℝ) ^ 2 ≤ ((w * p.1 + q.1 : ℤ) : ℝ) ^ 2 + ((w * p.2 + q.2 : ℤ) : ℝ) ^ 2 := by
        exact_mod_cast hx2
      refine le_trans ?_ hx2r
      rw [← sq_abs (x : ℝ)]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      rw [div_le_iff₀ (by positivity)]; linarith
  have hbox : ∀ q ∈ Q, ∀ j ∈ Finset.range k,
      volume (⋃ p ∈ (Finset.box j : Finset (ℤ × ℤ)), Z q p) ≤
      ENNReal.ofReal ((if j = 0 then 4 * Real.pi * η else 0) + 128 * Real.pi * η * ν ^ 2 / w) := by
    intro q hq j _
    refine (measure_biUnion_finset_le _ _).trans ?_
    have hpos : 0 ≤ 128 * Real.pi * η * ν ^ 2 / w := by positivity
    by_cases hj : j = 0
    · subst hj
      rw [Finset.box_zero, Finset.sum_singleton, ite_eq_left rfl]
      exact (hZ0 _ _).trans (ENNReal.ofReal_le_ofReal (by linarith))
    · refine (Finset.sum_le_card_nsmul _ _ _ (hZj q hq j hj)).trans ?_
      rw [Int.card_box hj, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ite_eq_right hj, zero_add]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      have : (j : ℝ) ≠ 0 := by exact_mod_cast hj
      push_cast; field_simp; ring
  have hq : ∀ q ∈ Q, volume (⋃ j ∈ Finset.range k, ⋃ p ∈ (Finset.box j : Finset (ℤ × ℤ)), Z q p) ≤
      ENNReal.ofReal ((4 * Real.pi + 128 * Real.pi * ν ^ 2) * η) := by
    intro q hq
    refine (measure_biUnion_finset_le _ _).trans ((Finset.sum_le_sum (hbox q hq)).trans ?_)
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => by split_ifs <;> positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' , Finset.sum_const, Finset.card_range,
      ite_eq_left (Finset.mem_range.2 (by omega)), nsmul_eq_mul]
    have : (k : ℝ) * (128 * Real.pi * η * ν ^ 2 / w) ≤ 128 * Real.pi * η * ν ^ 2 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm]
      gcongr
    linarith
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ hq).trans ?_))
  have hQc : Q.card = (4 * ν ^ 2 + 1) ^ 2 := by
    rw [hQ, Finset.card_product, Int.card_Icc, ← sq]
    congr 1
    rw [hN]; zify; rw [Int.toNat_of_nonneg (by nlinarith)]; ring
  rw [hQc, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  unfold Cb; push_cast; ring
