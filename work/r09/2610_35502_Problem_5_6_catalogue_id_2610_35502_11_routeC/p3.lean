
/-! ### Algebra of the boosted norm -/

lemma N_nonneg (θ s : ℝ) (w : E3) : 0 ≤ N θ s w := by unfold N; positivity

lemma N_neg (θ s : ℝ) (w : E3) : N θ s (-w) = N θ s w := by
  have h1 : Fa θ s (-w) = - Fa θ s w := by unfold Fa R; simp; ring
  have h2 : Fb θ s (-w) = - Fb θ s w := by unfold Fb; simp; ring
  have h3 : Fk θ (-w) = - Fk θ w := by unfold Fk; simp; ring
  unfold N; rw [h1, h2, h3, abs_neg, abs_neg, abs_neg]

lemma N_add (θ s : ℝ) (v w : E3) : N θ s (v + w) ≤ N θ s v + N θ s w := by
  have h1 : Fa θ s (v + w) = Fa θ s v + Fa θ s w := by unfold Fa R; simp; ring
  have h2 : Fb θ s (v + w) = Fb θ s v + Fb θ s w := by unfold Fb; simp; ring
  have h3 : Fk θ (v + w) = Fk θ v + Fk θ w := by unfold Fk; simp; ring
  have a (w : E3) : |Fa θ s w| ≤ N θ s w := le_max_left _ _
  have b (w : E3) : |Fb θ s w| ≤ N θ s w := (le_max_left _ _).trans (le_max_right _ _)
  have k (w : E3) : |Fk θ w| ≤ N θ s w := (le_max_right _ _).trans (le_max_right _ _)
  unfold N; rw [h1, h2, h3]
  exact max_le ((abs_add_le _ _).trans (add_le_add (a v) (a w)))
    (max_le ((abs_add_le _ _).trans (add_le_add (b v) (b w)))
      ((abs_add_le _ _).trans (add_le_add (k v) (k w))))

lemma N_tri (θ s : ℝ) (x y z : E3) : N θ s (x - z) ≤ N θ s (x - y) + N θ s (y - z) := by
  rw [← sub_add_sub_cancel x y z]; exact N_add _ _ _ _

lemma N_comm (θ s : ℝ) (x y : E3) : N θ s (x - y) = N θ s (y - x) := by
  rw [← neg_sub, N_neg]

lemma H_sub (θ s : ℝ) (v w : E3) : H θ s (v - w) = H θ s v - H θ s w := by
  unfold H Fa Fk R; simp; ring

lemma H_le (θ s : ℝ) (w : E3) : |H θ s w| ≤ 2 * N θ s w := by
  have a : |Fa θ s w| ≤ N θ s w := le_max_left _ _
  have k : |Fk θ w| ≤ N θ s w := (le_max_right _ _).trans (le_max_right _ _)
  unfold H
  linarith [abs_add_le (Fa θ s w) (Fk θ w)]

lemma H_inner (θ s : ℝ) : ∃ l : E3, ∀ w, H θ s w = ⟪l, w⟫ := by
  refine ⟨!₂[(1 / s ^ 2 - 1) * Real.cos (2 * Real.pi * θ),
    (1 / s ^ 2 - 1) * Real.sin (2 * Real.pi * θ), 1 / s ^ 2 + 1], fun w => ?_⟩
  simp only [PiLp.inner_apply, Fin.sum_univ_three]
  simp [H, Fa, Fk, R]
  ring

lemma norm_sq (w : E3) : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp

lemma norm_le_N (θ s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) (w : E3) : ‖w‖ ≤ 2 * N θ s w := by
  have a : |Fa θ s w| ≤ N θ s w := le_max_left _ _
  have b : |Fb θ s w| ≤ N θ s w := (le_max_left _ _).trans (le_max_right _ _)
  have k : |Fk θ w| ≤ N θ s w := (le_max_right _ _).trans (le_max_right _ _)
  have h1 : s ^ 2 * Fa θ s w = R θ w := by unfold Fa; field_simp
  have h2 : s * Fb θ s w =
    (- w 0 * Real.sin (2 * Real.pi * θ) + w 1 * Real.cos (2 * Real.pi * θ)) := by
    unfold Fb; field_simp
  have n0 := N_nonneg θ s w
  set n := N θ s w
  have hs2 : s ^ 2 ≤ 1 := by nlinarith
  have h1' : |R θ w| ≤ n := by
    rw [← h1, abs_mul, abs_of_pos (by positivity : 0 < s ^ 2)]
    nlinarith [abs_nonneg (Fa θ s w)]
  have h2' : |- w 0 * Real.sin (2 * Real.pi * θ) + w 1 * Real.cos (2 * Real.pi * θ)| ≤ n := by
    rw [← h2, abs_mul, abs_of_pos hs]
    nlinarith [abs_nonneg (Fb θ s w)]
  have sq1 := sq_le_sq' (abs_le.1 h1').1 (abs_le.1 h1').2
  have sq2 := sq_le_sq' (abs_le.1 h2').1 (abs_le.1 h2').2
  have sq3 := sq_le_sq' (abs_le.1 k).1 (abs_le.1 k).2
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_sq]
  unfold R at sq1
  unfold Fk at sq3
  have hcs := Real.sin_sq_add_cos_sq (2 * Real.pi * θ)
  set c := Real.cos (2 * Real.pi * θ)
  set S := Real.sin (2 * Real.pi * θ)
  have : w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2 = ((w 0 * c + w 1 * S + w 2) ^ 2
      + (w 2 - w 0 * c - w 1 * S) ^ 2) / 2 + (- w 0 * S + w 1 * c) ^ 2 := by
    linear_combination (-(w 0 ^ 2 + w 1 ^ 2)) * hcs
  rw [this]
  nlinarith

lemma N_le_norm (θ s : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) (w : E3) : N θ s w ≤ 2 * ‖w‖ / s ^ 2 := by
  have hn := norm_sq w
  have hcs := Real.sin_sq_add_cos_sq (2 * Real.pi * θ)
  have n0 := norm_nonneg w
  have hs2 : s ^ 2 ≤ 1 := by nlinarith
  have hs3 : s ^ 2 ≤ s := by nlinarith
  unfold N Fa Fb Fk R
  set c := Real.cos (2 * Real.pi * θ)
  set S := Real.sin (2 * Real.pi * θ)
  set n := ‖w‖
  have h2 : |w 2| ≤ n := abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (w 0), sq_nonneg (w 1)]) n0
  have h1 : |w 0 * c + w 1 * S| ≤ n :=
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (w 0 * S - w 1 * c), sq_nonneg (w 2)]) n0
  have h3 : |-w 0 * S + w 1 * c| ≤ n :=
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg (w 0 * c + w 1 * S), sq_nonneg (w 2)]) n0
  have hsp : 0 < s ^ 2 := by positivity
  refine max_le ?_ (max_le ?_ ?_)
  · rw [abs_div, abs_of_pos hsp]
    gcongr
    linarith [abs_add_le (w 0 * c + w 1 * S) (w 2)]
  · rw [abs_div, abs_of_pos hs]
    calc _ ≤ n / s := by gcongr
      _ ≤ n / s ^ 2 := by gcongr
      _ ≤ _ := by gcongr; linarith
  · calc |w 2 - w 0 * c - w 1 * S| = |w 2 - (w 0 * c + w 1 * S)| := by ring_nf
      _ ≤ |w 2| + |w 0 * c + w 1 * S| := abs_sub _ _
      _ ≤ 2 * n := by linarith
      _ ≤ _ := by rw [le_div_iff₀ hsp]; nlinarith

/-! ### The cone lemma -/

/-- The information available at a good point `x`. -/
def Good (E : Set E3) (θ s M η ρ : ℝ) (x : E3) : Prop :=
  ∃ K : Set ℝ, IsCompact K ∧ K ⊆ closedBall θ (2 * s) ∧
    volume (closedBall θ (2 * s) \ K) ≤ ENNReal.ofReal (η * s) ∧
    (∀ t ∈ K, ∀ w : ℝ, 0 < w →
      (μH[1] : Measure E3).restrict E {y | |R t (y - x)| < w} ≤ ENNReal.ofReal (M * w)) ∧
    ∀ t ∈ K, ∀ y ∈ E, y ≠ x → dist y x ≤ ρ → R t (y - x) ≠ 0

lemma cone (E A : Set E3) (hE : PurelyUnrectifiable E) (hAE : A ⊆ E) (θ s M η ρ δ : ℝ)
    (hs : 0 < s) (hs1 : s ≤ 1) (hM : 0 ≤ M) (hη : 0 ≤ η) (hη1 : η ≤ 1) (hδ : 0 < δ)
    (hδρ : 8 * δ ≤ ρ) (hA : ∀ x ∈ A, Good E θ s M η ρ x) (x₀ : E3) :
    (μH[1] : Measure E3).restrict E {y ∈ A | N θ s (y - x₀) ≤ δ}
      ≤ ENNReal.ofReal (1200000 * (M * η) * s ^ 2 * δ) := by
  set μ := (μH[1] : Measure E3).restrict E with hμ
  have := Measure.nullSingletonClass_hausdorff E3 (d := 1) one_pos
  set B := {y ∈ A | N θ s (y - x₀) ≤ δ} with hB
  have hBE : B ⊆ E := fun y hy => hAE hy.1
  have hB2 : ∀ x ∈ B, ∀ y ∈ B, N θ s (y - x) ≤ 2 * δ := by
    intro x hx y hy
    have := N_tri θ s y x₀ x
    rw [N_comm θ s x₀ x] at this
    linarith [hx.2, hy.2]
  let D : E3 → Set ℝ := fun x => (fun y => N θ s (y - x)) '' {y ∈ B | |H θ s (y - x)| ≤ N θ s (y - x) / 16}
  let h : E3 → ℝ := fun x => sSup (D x)
  have hbdd : ∀ x ∈ B, BddAbove (D x) := by
    intro x hx
    refine ⟨2 * δ, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact hB2 x hx y hy.1
  have hleh : ∀ x ∈ B, ∀ y ∈ B, |H θ s (y - x)| ≤ N θ s (y - x) / 16 → N θ s (y - x) ≤ h x :=
    fun x hx y hy hxy => le_csSup (hbdd x hx) ⟨y, ⟨hy, hxy⟩, rfl⟩
  have hself : ∀ x ∈ B, (D x).Nonempty := by
    intro x hx
    refine ⟨_, x, ⟨hx, ?_⟩, rfl⟩
    have : H θ s (x - x) = 0 := by rw [H_sub, sub_self]
    rw [this, abs_zero]
    linarith [N_nonneg θ s (x - x)]
  have hh2 : ∀ x ∈ B, h x ≤ 2 * δ := by
    intro x hx
    apply csSup_le (hself x hx)
    rintro _ ⟨y, hy, rfl⟩
    exact hB2 x hx y hy.1
  -- the part lying on a Lipschitz graph
  have hB0 : μ {x ∈ B | h x ≤ 0} = 0 := by
    rw [hμ, Measure.restrict_eq_self _ (show {x ∈ B | h x ≤ 0} ⊆ E from fun x hx => hBE hx.1)]
    obtain ⟨l, hl⟩ := H_inner θ s
    refine graph_null E _ hE (fun x hx => hBE hx.1) l 32 ?_
    intro x hx y hy
    rw [← hl]
    have h1 := norm_le_N θ s hs hs1 (y - x)
    by_cases hc : |H θ s (y - x)| ≤ N θ s (y - x) / 16
    · have := hleh x hx.1 y hy.1 hc
      linarith [hx.2, abs_nonneg (H θ s (y - x))]
    · push Not at hc
      linarith
  -- mass of a spacelike cone at a point of `B`
  have hcone : ∀ x ∈ B, ∀ r, 0 < r → r ≤ 4 * δ →
      μ {y ∈ B | N θ s (y - x) ≤ r ∧ |H θ s (y - x)| ≤ N θ s (y - x) / 4}
        ≤ ENNReal.ofReal (M * (800 * s * r) * (η * s)) := by
    intro x hx r hr hr4
    obtain ⟨K, hKc, hKs, hKv, hi, hii⟩ := hA x hx.1
    have h1 := strip μ K hKc θ s r M η x hs hs1 hr hM hη1 hKv hKs hi
      ({y ∈ B | N θ s (y - x) ≤ r ∧ |H θ s (y - x)| ≤ N θ s (y - x) / 4} \ {x}) (by
        rintro y ⟨⟨hy, hy1, hy2⟩, hyx⟩
        refine ⟨hy1, hy2, fun t ht => hii t ht y (hBE hy) hyx ?_⟩
        rw [dist_eq_norm]
        linarith [norm_le_N θ s hs hs1 (y - x)])
    rwa [measure_sdiff_null (measure_singleton x)] at h1
  have hmain : μ {x ∈ B | 0 < h x} ≤ ENNReal.ofReal (2400 * 80 * (M * η) * s ^ 2 * (6 * δ)) := by
    refine vit μ _ (H θ s) (fun x => h x / 80) (closedBall (H θ s x₀) (3 * δ)) (2 * δ) (6 * δ)
      _ (by positivity) ?_ ?_ ?_ ?_
    · rintro x ⟨hx, hpos⟩
      exact ⟨by positivity, by linarith [hh2 x hx]⟩
    · rintro x ⟨hx, hpos⟩ t ht
      rw [mem_closedBall, Real.dist_eq] at *
      have h1 := H_le θ s (x - x₀)
      rw [H_sub] at h1
      have h2 := abs_sub_le t (H θ s x) (H θ s x₀)
      linarith [hh2 x hx, hx.2]
    · rw [Real.volume_closedBall]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    · rintro x ⟨hx, hpos⟩
      obtain ⟨_, ⟨y, ⟨hy, hyH⟩, rfl⟩, hylt⟩ :=
        exists_lt_of_lt_csSup (hself x hx) (show 3 / 4 * h x < h x by linarith)
      have hyle := hleh x hx y hy hyH
      dsimp only at hylt
      have hx2 := hh2 x hx
      have hsub : {z ∈ {x ∈ B | 0 < h x} | |H θ s z - H θ s x| ≤ 5 * (h x / 80)} ⊆
          {z ∈ B | N θ s (z - x) ≤ h x ∧ |H θ s (z - x)| ≤ N θ s (z - x) / 4} ∪
          {z ∈ B | N θ s (z - y) ≤ 2 * h x ∧ |H θ s (z - y)| ≤ N θ s (z - y) / 4} := by
        rintro z ⟨⟨hz, -⟩, hzH⟩
        rw [← H_sub] at hzH
        have hzN : N θ s (z - x) ≤ h x := by
          by_contra hc
          push Not at hc
          have := hleh x hx z hz (by linarith)
          linarith
        have t1 := N_tri θ s z x y
        have t2 := N_tri θ s y z x
        rw [N_comm θ s x y] at t1
        rw [N_comm θ s y z] at t2
        by_cases hc : |H θ s (z - x)| ≤ N θ s (z - x) / 4
        · exact Or.inl ⟨hz, hzN, hc⟩
        · right
          push Not at hc
          refine ⟨hz, by linarith, ?_⟩
          have : |H θ s (z - y)| ≤ |H θ s (z - x)| + |H θ s (y - x)| := by
            have e : H θ s (z - y) = H θ s (z - x) - H θ s (y - x) := by
              simp only [H_sub]; ring
            rw [e]; exact abs_sub _ _
          linarith
      calc _ ≤ _ := measure_mono hsub
        _ ≤ _ := measure_union_le _ _
        _ ≤ ENNReal.ofReal (M * (800 * s * h x) * (η * s))
            + ENNReal.ofReal (M * (800 * s * (2 * h x)) * (η * s)) :=
            add_le_add (hcone x hx _ hpos (by linarith))
              (hcone y hy _ (by linarith) (by linarith))
        _ = _ := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1; ring
  calc μ B ≤ μ ({x ∈ B | h x ≤ 0} ∪ {x ∈ B | 0 < h x}) := by
        refine measure_mono fun x hx => ?_
        rcases le_or_gt (h x) 0 with h1 | h1
        · exact Or.inl ⟨hx, h1⟩
        · exact Or.inr ⟨hx, h1⟩
    _ ≤ _ := measure_union_le _ _
    _ ≤ _ := by
        rw [hB0, zero_add]
        refine hmain.trans (ENNReal.ofReal_le_ofReal ?_)
        have : 0 ≤ M * η * s ^ 2 * δ := by positivity
        nlinarith

/-! ### The density step -/

lemma core (E A : Set E3) (hE : PurelyUnrectifiable E) (hEfin : μH[1] E < ∞)
    (hAE : A ⊆ E) (hAm : MeasurableSet A) (θ s M η ρ : ℝ)
    (hs : 0 < s) (hs1 : s ≤ 1) (hM : 0 ≤ M) (hη : 0 ≤ η) (hη1 : η ≤ 1) (hρ : 0 < ρ)
    (hMη : M * η ≤ 1 / 10000000) (hA : ∀ x ∈ A, Good E θ s M η ρ x) :
    μH[1] A = 0 := by
  have := Measure.nullSingletonClass_hausdorff E3 (d := 1) one_pos
  have key : (2 : ℝ≥0∞) • (μH[1] : Measure E3).restrict A ≤ μH[1] := by
    refine Measure.le_hausdorffMeasure 1 _ (ENNReal.ofReal (ρ * s ^ 2 / 16))
      (ENNReal.ofReal_pos.2 (by positivity)) ?_
    intro U hU
    rw [ENNReal.rpow_one, smul_apply, smul_eq_mul, Measure.restrict_apply' hAm]
    rcases (U ∩ A).eq_empty_or_nonempty with h0 | ⟨x, hxU, hxA⟩
    · rw [h0]; simp
    have hfin : ediam U ≠ ∞ := (hU.trans_lt ENNReal.ofReal_lt_top).ne
    set d := (ediam U).toReal with hd
    have hdU : ediam U = ENNReal.ofReal d := (ENNReal.ofReal_toReal hfin).symm
    have hd0 : 0 ≤ d := ENNReal.toReal_nonneg
    have hdist : ∀ y ∈ U, ‖y - x‖ ≤ d := by
      intro y hy
      have := edist_le_ediam_of_mem hy hxU
      rw [hdU, edist_dist, ENNReal.ofReal_le_ofReal_iff hd0, dist_eq_norm] at this
      exact this
    rcases hd0.eq_or_lt with h0 | hpos
    · have hs' : (U ∩ A) ⊆ {x} := by
        intro y hy
        have := hdist y hy.1
        rw [← h0] at this
        exact sub_eq_zero.1 (norm_le_zero_iff.1 this)
      rw [measure_mono_null hs' (measure_singleton x)]; simp
    have hdle : d ≤ ρ * s ^ 2 / 16 := by
      rwa [hdU, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hU
    have hsp : 0 < s ^ 2 := by positivity
    have hc := cone E A hE hAE θ s M η ρ (2 * d / s ^ 2) hs hs1 hM hη hη1 (by positivity)
      (by rw [← mul_div_assoc, div_le_iff₀ hsp]; linarith) hA x
    have hsub : U ∩ A ⊆ {y ∈ A | N θ s (y - x) ≤ 2 * d / s ^ 2} := by
      intro y hy
      refine ⟨hy.2, (N_le_norm θ s hs hs1 _).trans ?_⟩
      gcongr
      exact hdist y hy.1
    rw [Measure.restrict_eq_self _
      (show {y ∈ A | N θ s (y - x) ≤ 2 * d / s ^ 2} ⊆ E from fun y hy => hAE hy.1)] at hc
    have h2 := (measure_mono hsub).trans hc
    calc 2 * μH[1] (U ∩ A) ≤ ENNReal.ofReal 2 *
          ENNReal.ofReal (1200000 * (M * η) * s ^ 2 * (2 * d / s ^ 2)) := by
          rw [ENNReal.ofReal_ofNat]; gcongr
      _ = ENNReal.ofReal (4800000 * (M * η) * d) := by
          rw [← ENNReal.ofReal_mul (by norm_num)]; congr 1; field_simp; ring
      _ ≤ ediam U := by
          rw [hdU]; apply ENNReal.ofReal_le_ofReal; nlinarith
  have h1 := key A
  rw [smul_apply, smul_eq_mul, Measure.restrict_apply_self] at h1
  have hfin : μH[1] A ≠ ∞ := ((measure_mono hAE).trans_lt hEfin).ne
  by_contra hne
  have : μH[1] A < 2 * μH[1] A := by
    rw [two_mul]; exact ENNReal.lt_add_right hfin hne
  exact absurd h1 (not_le.2 this)
