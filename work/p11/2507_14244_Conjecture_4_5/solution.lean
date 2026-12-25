import Mathlib

namespace Swarm

/-- The function `f_α : ℕ → ℤ` of Bényi and Ćurgus (equation (1.2) of arXiv:2507.14244),
`f_α(n) = ⌊α² n⌋ - ⌊α ⌊α n⌋⌋`. In the paper `ℕ` is the set of positive integers, hence `ℕ+`. -/
noncomputable def f (α : ℝ) (n : ℕ+) : ℤ :=
  ⌊α ^ 2 * (n : ℝ)⌋ - ⌊α * (⌊α * (n : ℝ)⌋ : ℝ)⌋

/-- Conjecture 4.5 of Á. Bényi and B. Ćurgus, "Floor, ceiling and the space between",
arXiv:2507.14244: for all irrational numbers `α ∈ (0, 1)` the range of `f_α` is `{0, 1}`. -/
def Statement : Prop :=
  ∀ α : ℝ, Irrational α → α ∈ Set.Ioo (0 : ℝ) 1 → Set.range (f α) = {0, 1}

/-- Simultaneous approximation: two reals have a common multiplier `N ≥ 2` bringing both
within `ε` of integers. -/
lemma simul (x y ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, 2 ≤ N ∧ ∃ p q : ℤ, |x * N - p| < ε ∧ |y * N - q| < ε := by
  have hc : IsCompact ((Set.Icc (0 : ℝ) 1) ×ˢ (Set.Icc (0 : ℝ) 1)) :=
    isCompact_Icc.prod isCompact_Icc
  let u : ℕ → ℝ × ℝ := fun n => (Int.fract (x * n), Int.fract (y * n))
  have hu : ∀ n, u n ∈ (Set.Icc (0 : ℝ) 1) ×ˢ (Set.Icc (0 : ℝ) 1) := fun n =>
    ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩, ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩
  obtain ⟨a, -, φ, hφ, hlim⟩ := hc.tendsto_subseq hu
  obtain ⟨M, hM⟩ := Metric.cauchySeq_iff.1 hlim.cauchySeq ε hε
  have hd := hM (M + 2) (by omega) M le_rfl
  have h1 : φ M < φ (M + 1) := hφ (by omega)
  have h2 : φ (M + 1) < φ (M + 2) := hφ (by omega)
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hd
  simp only [Function.comp, u, Int.fract] at hd
  refine ⟨φ (M + 2) - φ M, by omega, ⌊x * φ (M + 2)⌋ - ⌊x * φ M⌋,
    ⌊y * φ (M + 2)⌋ - ⌊y * φ M⌋, ?_, ?_⟩
  · rw [Nat.cast_sub (by omega)]
    push_cast
    convert hd.1 using 2
    ring
  · rw [Nat.cast_sub (by omega)]
    push_cast
    convert hd.2 using 2
    ring

/-- For `b > 1` irrational there are integers `k ≥ 1`, `m`, `n` with
`m < b k`, `b² k ≤ n < b (m + 1)`. -/
lemma key (b : ℝ) (hb : 1 < b) (hirr : Irrational b) :
    ∃ k m n : ℤ, 1 ≤ k ∧ (m : ℝ) < b * k ∧ b ^ 2 * k ≤ n ∧ (n : ℝ) < b * (m + 1) := by
  by_contra hcon
  push Not at hcon
  have ha1 : (⌊b⌋ : ℝ) < b := lt_of_le_of_ne (Int.floor_le b) (fun h => hirr ⟨⌊b⌋, by simpa using h⟩)
  have ha2 : b < ⌊b⌋ + 1 := Int.lt_floor_add_one b
  have hc1 : (⌊b ^ 2⌋ : ℝ) ≤ b ^ 2 := Int.floor_le _
  have hc2 : b ^ 2 < ⌊b ^ 2⌋ + 1 := Int.lt_floor_add_one _
  rcases hc1.eq_or_lt with h0 | hlt
  · have := hcon 1 ⌊b⌋ ⌊b ^ 2⌋ le_rfl (by simpa using ha1) (by simp [h0])
    rw [h0] at this
    nlinarith
  · have h1 := hcon 1 ⌊b⌋ (⌊b ^ 2⌋ + 1) le_rfl (by simpa using ha1) (by push_cast; linarith)
    push_cast at h1
    obtain ⟨ε, hε, e1, e2, e3⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ⌊b⌋ + 1 - b ∧ ε ≤ b ^ 2 - ⌊b ^ 2⌋ ∧
        ε * (1 + b) ≤ b - 1 := by
      refine ⟨min (⌊b⌋ + 1 - b) (min (b ^ 2 - ⌊b ^ 2⌋) ((b - 1) / (1 + b))), ?_, ?_, ?_, ?_⟩
      · refine lt_min (by linarith) (lt_min (by linarith) (div_pos (by linarith) (by linarith)))
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · rw [← le_div_iff₀ (by linarith)]
        exact (min_le_right _ _).trans (min_le_right _ _)
    obtain ⟨N, hN, p, q, hp, hq⟩ := simul b (b ^ 2) ε hε
    rw [abs_lt] at hp hq
    have h2 := hcon ((N : ℤ) - 1) (p - ⌊b⌋ - 1) (q - ⌊b ^ 2⌋) (by omega)
      (by push_cast; linarith) (by push_cast; linarith)
    push_cast at h2
    nlinarith [mul_lt_mul_of_pos_left hp.2 (by linarith : 0 < b)]

theorem solution : Statement := by
  intro α hirr hα
  obtain ⟨h0, h1⟩ := hα
  apply Set.Subset.antisymm
  · rintro _ ⟨n, rfl⟩
    have hn : (0 : ℝ) < (n : ℝ) := by exact_mod_cast n.pos
    have a1 := Int.floor_le (α * (n : ℝ))
    have a2 := Int.lt_floor_add_one (α * (n : ℝ))
    have b1 : α * (⌊α * (n : ℝ)⌋ : ℝ) ≤ α ^ 2 * n := by nlinarith
    have b2 : α ^ 2 * n < α * (⌊α * (n : ℝ)⌋ : ℝ) + 1 := by nlinarith
    have c1 := Int.floor_le_floor b1
    have c2 := Int.floor_le_floor b2.le
    rw [Int.floor_add_one] at c2
    simp only [f, Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  · rintro z (rfl | rfl)
    · refine ⟨1, ?_⟩
      have e1 : ⌊α⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨h0.le, h1⟩
      have e2 : ⌊α ^ 2⌋ = 0 := Int.floor_eq_zero_iff.2 ⟨by positivity, by nlinarith⟩
      simp [f, e1, e2]
    · obtain ⟨k, m, n, hk, hm, hn, hn'⟩ := key α⁻¹ ((one_lt_inv₀ h0).2 h1) hirr.inv
      have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hαi : α * α⁻¹ = 1 := mul_inv_cancel₀ h0.ne'
      have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (by positivity) hn
      have hnpos' : 0 < n := by exact_mod_cast hnpos
      have g1 : α * m < k := by
        have := mul_lt_mul_of_pos_left hm h0
        rwa [← mul_assoc, hαi, one_mul] at this
      have g2 : (k : ℝ) ≤ α ^ 2 * n := by
        have := mul_le_mul_of_nonneg_left hn (sq_nonneg α)
        rwa [← mul_assoc, ← mul_pow, hαi, one_pow, one_mul] at this
      have g3 : α * n < m + 1 := by
        have := mul_lt_mul_of_pos_left hn' h0
        rwa [← mul_assoc, hαi, one_mul] at this
      have g4 : (m : ℝ) ≤ α * n := by
        by_contra h
        push Not at h
        nlinarith
      obtain ⟨N, hcast⟩ : ∃ N : ℕ+, (N : ℝ) = n := by
        refine ⟨⟨n.toNat, by omega⟩, ?_⟩
        have : ((n.toNat : ℕ) : ℤ) = n := Int.toNat_of_nonneg hnpos'.le
        exact_mod_cast congrArg (Int.cast : ℤ → ℝ) this
      refine ⟨N, ?_⟩
      have i1 : ⌊α * (n : ℝ)⌋ = m := Int.floor_eq_iff.2 ⟨g4, g3⟩
      have i2 : k ≤ ⌊α ^ 2 * (n : ℝ)⌋ := Int.le_floor.2 g2
      have i3 : ⌊α * (m : ℝ)⌋ < k := Int.floor_lt.2 g1
      have b2 : α ^ 2 * n < α * m + 1 := by nlinarith
      have c2 := Int.floor_le_floor b2.le
      rw [Int.floor_add_one] at c2
      simp only [f, hcast, i1]
      omega

end Swarm
