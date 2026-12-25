
/-! ### Mass of a spacelike cone -/

lemma strip (μ : Measure E3) (K : Set ℝ) (hKc : IsCompact K) (θ s h M η : ℝ) (x : E3)
    (hs : 0 < s) (hs1 : s ≤ 1) (hh : 0 < h) (hM : 0 ≤ M) (hη1 : η ≤ 1)
    (hKv : volume (closedBall θ (2 * s) \ K) ≤ ENNReal.ofReal (η * s))
    (hKs : K ⊆ closedBall θ (2 * s))
    (hi : ∀ t ∈ K, ∀ w : ℝ, 0 < w → μ {y | |R t (y - x)| < w} ≤ ENNReal.ofReal (M * w))
    (Y : Set E3)
    (hY : ∀ y ∈ Y, N θ s (y - x) ≤ h ∧ |H θ s (y - x)| ≤ N θ s (y - x) / 4 ∧
      ∀ t ∈ K, R t (y - x) ≠ 0) :
    μ Y ≤ ENNReal.ofReal (M * (800 * s * h) * (η * s)) := by
  have hKne : K.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    rw [hne, sdiff_empty, Real.volume_closedBall,
      ENNReal.ofReal_le_ofReal_iff' ] at hKv
    rcases hKv with h1 | h1 <;> nlinarith
  have hex : ∀ y, ∃ t, y ∈ Y → |t - θ| ≤ s ∧ R t (y - x) = 0 := by
    intro y
    by_cases hy : y ∈ Y
    · obtain ⟨t, ht⟩ := R_root θ s hs (y - x) (hY y hy).2.1
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => absurd h hy⟩
  choose g hg using hex
  have hpos : ∀ y ∈ Y, 0 < infDist (g y) K := by
    intro y hy
    rw [← hKc.isClosed.notMem_iff_infDist_pos hKne]
    intro hmem
    exact (hY y hy).2.2 _ hmem (hg y hy).2
  have hle : ∀ y ∈ Y, infDist (g y) K ≤ s := by
    intro y hy
    by_contra hlt
    push Not at hlt
    have hsub : closedBall (g y) s ⊆ closedBall θ (2 * s) \ K := by
      intro t ht
      rw [mem_closedBall, Real.dist_eq] at ht
      refine ⟨?_, fun htK => ?_⟩
      · rw [mem_closedBall, Real.dist_eq]
        have := abs_sub_le t (g y) θ
        linarith [(hg y hy).1]
      · have := infDist_le_dist_of_mem (x := g y) htK
        rw [Real.dist_eq, abs_sub_comm] at this
        linarith
    have := (measure_mono hsub).trans hKv
    rw [Real.volume_closedBall, ENNReal.ofReal_le_ofReal_iff'] at this
    rcases this with h1 | h1 <;> nlinarith
  refine vit μ Y g (fun y => infDist (g y) K / 2) (closedBall θ (2 * s) \ K) s (η * s)
    (M * (800 * s * h)) (by positivity) ?_ ?_ hKv ?_
  · intro y hy
    exact ⟨by linarith [hpos y hy], by linarith [hle y hy, hpos y hy]⟩
  · intro y hy t ht
    rw [mem_closedBall, Real.dist_eq] at ht
    refine ⟨?_, fun htK => ?_⟩
    · rw [mem_closedBall, Real.dist_eq]
      have := abs_sub_le t (g y) θ
      linarith [(hg y hy).1, hle y hy]
    · have := infDist_le_dist_of_mem (x := g y) htK
      rw [Real.dist_eq, abs_sub_comm] at this
      linarith [hpos y hy]
  · intro y hy
    obtain ⟨v, hvK, hv⟩ := hKc.exists_infDist_eq_dist hKne (g y)
    have hp := hpos y hy
    set d := infDist (g y) K
    rw [Real.dist_eq] at hv
    have hvb : |v - θ| ≤ 2 * s := by simpa [Real.dist_eq] using hKs hvK
    refine (measure_mono ?_).trans ((hi v hvK (800 * s * h * (d / 2)) (by positivity)).trans
      (le_of_eq (by ring_nf)))
    rintro z ⟨hz, hzd⟩
    have h1 := R_lip θ s h hs hs1 (z - x) (hY z hz).1 v (g z) hvb (by linarith [(hg z hz).1])
    rw [(hg z hz).2, sub_zero] at h1
    have h2 : |v - g z| ≤ 7 * (d / 2) := by
      have := abs_sub_le v (g y) (g z)
      rw [abs_sub_comm v (g y), ← hv, abs_sub_comm (g y) (g z)] at this
      linarith
    calc |R v (z - x)| ≤ 100 * s * h * |v - g z| := h1
      _ ≤ 100 * s * h * (7 * (d / 2)) := by gcongr
      _ < 800 * s * h * (d / 2) := by nlinarith [mul_pos (mul_pos hs hh) hp]

/-! ### Lipschitz graphs -/

/-- Pure `1`-unrectifiability of `E ⊆ ℝ³`: `E` meets every (rotated) graph of a Lipschitz function
over a line in a set of zero `ℋ¹`-measure. The graph over the line spanned by the unit vector `e`
is `{t e + F t : t ∈ ℝ}`, where `F` is Lipschitz with values in the plane orthogonal to `e`. -/
def PurelyUnrectifiable (E : Set E3) : Prop :=
  ∀ (e : E3), ‖e‖ = 1 → ∀ (F : ℝ → E3) (K : ℝ≥0), LipschitzWith K F → (∀ t, ⟪e, F t⟫ = 0) →
    μH[1] (E ∩ range fun t : ℝ => t • e + F t) = 0

lemma graph_null (E B : Set E3) (hE : PurelyUnrectifiable E) (hB : B ⊆ E) (l : E3) (C : ℝ)
    (h : ∀ x ∈ B, ∀ y ∈ B, ‖y - x‖ ≤ C * |⟪l, y - x⟫|) : μH[1] B = 0 := by
  by_cases hl : l = 0
  · have hsub : B.Subsingleton := by
      intro x hx y hy
      have := h y hy x hx
      rw [hl, inner_zero_left, abs_zero, mul_zero] at this
      exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
    have := Measure.nullSingletonClass_hausdorff E3 (d := 1) one_pos
    exact hsub.measure_zero _
  have hl0 : 0 < ‖l‖ := norm_pos_iff.2 hl
  set e : E3 := ‖l‖⁻¹ • l with he
  have he1 : ‖e‖ = 1 := by rw [he, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hl0.ne']
  have hee : ⟪e, e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he1]; norm_num
  set C' : ℝ≥0 := (|C| * ‖l‖).toNNReal
  have hC' : (C' : ℝ) = |C| * ‖l‖ := Real.coe_toNNReal _ (by positivity)
  have h' : ∀ x ∈ B, ∀ y ∈ B, ‖y - x‖ ≤ C' * |⟪e, y⟫ - ⟪e, x⟫| := by
    intro x hx y hy
    refine (h x hx y hy).trans ?_
    rw [← inner_sub_right, he, real_inner_smul_left, abs_mul, abs_inv, abs_norm, hC']
    have : |C| * ‖l‖ * (‖l‖⁻¹ * |⟪l, y - x⟫|) = |C| * |⟪l, y - x⟫| := by field_simp
    rw [this]
    gcongr
    exact le_abs_self C
  let f : E3 → ℝ := fun y => ⟪e, y⟫
  have hinj : InjOn f B := by
    intro x hx y hy hxy
    have := h' y hy x hx
    have h0 : ⟪e, x⟫ - ⟪e, y⟫ = 0 := sub_eq_zero.2 hxy
    rw [h0, abs_zero, mul_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
  let G : ℝ → E3 := fun t => Function.invFunOn f B t - t • e
  have hGf : ∀ y ∈ B, G (f y) = y - f y • e := by
    intro y hy
    simp only [G]
    rw [hinj.leftInvOn_invFunOn hy]
  have hG : LipschitzOnWith (C' + 1) G (f '' B) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    rw [hGf x hx, hGf y hy, dist_eq_norm, Real.dist_eq]
    have : x - f x • e - (y - f y • e) = (x - y) - (f x - f y) • e := by module
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, he1, mul_one, Real.norm_eq_abs, NNReal.coe_add, NNReal.coe_one, add_mul, one_mul]
    gcongr
    exact h' y hy x hx
  obtain ⟨G', hG', hGG⟩ := hG.extend_finite_dimension
  let P : E3 →L[ℝ] E3 := ContinuousLinearMap.id ℝ E3 - (innerSL ℝ e).smulRight e
  have hP : ∀ v, P v = v - ⟪e, v⟫ • e := fun v => by simp [P]
  have hnull := hE e he1 (fun t => P (G' t)) _ (P.lipschitzWith.comp hG') (by
    intro t
    rw [hP, inner_sub_right, inner_smul_right, hee]; ring)
  refine measure_mono_null ?_ hnull
  intro y hy
  refine ⟨hB hy, f y, ?_⟩
  simp only
  rw [← hGG (mem_image_of_mem f hy), hGf y hy, hP, inner_sub_right, inner_smul_right, hee]
  simp only [f]
  module
