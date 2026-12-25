
noncomputable def Nn (t τ : ℝ) (v : V) : ℝ := |bv t v| + τ * |av t v|

lemma Nn_nonneg {t τ : ℝ} (h0 : 0 < τ) (v : V) : 0 ≤ Nn t τ v := by unfold Nn; positivity

lemma Nn_tri {t τ : ℝ} (h0 : 0 < τ) (x y z : V) :
    Nn t τ (x - y) ≤ Nn t τ (z - x) + Nn t τ (z - y) := by
  unfold Nn
  simp only [av_sub, bv_sub]
  have e1 : |bv t x - bv t y| ≤ |bv t z - bv t x| + |bv t z - bv t y| := by
    have := abs_sub (bv t z - bv t y) (bv t z - bv t x)
    rw [show bv t z - bv t y - (bv t z - bv t x) = bv t x - bv t y by ring] at this
    linarith
  have e2 : |av t x - av t y| ≤ |av t z - av t x| + |av t z - av t y| := by
    have := abs_sub (av t z - av t y) (av t z - av t x)
    rw [show av t z - av t y - (av t z - av t x) = av t x - av t y by ring] at this
    linarith
  nlinarith

/-- the good-point hypotheses at `x` relative to a set `A` -/
structure Good (μ : Measure V) (A : Set V) (G : Set ℝ) (t τ M η : ℝ) (x : V) : Prop where
  strip : ∀ θ ∈ G, ∀ l > 0, μ {z | |P θ (z - x)| < l} ≤ ENNReal.ofReal (M * l)
  fib : ∀ z ∈ A, z ≠ x → ∀ θ ∈ G, P θ (z - x) ≠ 0
  dens : ∀ u, 0 < u → u ≤ 2 * τ → volume (closedBall t u \ G) ≤ ENNReal.ofReal (η * u)

lemma slab_mass (μ : Measure V) (A Q : Set V) (G : V → Set ℝ) {t τ h M η : ℝ}
    (h0 : 0 < τ) (h1 : τ ≤ 1 / 2) (hh : 0 < h) (hM : 0 < M) (hη : 0 < η)
    (hη1 : η ≤ 1 / 10) (hQA : Q ⊆ A) (hgood : ∀ x ∈ A, Good μ A (G x) t τ M η x)
    (hdiam : ∀ x ∈ Q, ∀ y ∈ Q, ‖y - x‖ ≤ 2 * h)
    (hq : ∀ x ∈ Q, ∀ y ∈ Q, |qv t τ (y - x)| ≤ 2 * (τ ^ 2 / 1000 * h))
    (hbig : ∃ x ∈ Q, ∃ y ∈ Q, τ * h / 8 ≤ Nn t τ (y - x)) :
    μ Q ≤ ENNReal.ofReal (4160 * M * η * (τ ^ 2 * h)) := by
  set W : Set ℝ := {r | ∃ x ∈ Q, ∃ y ∈ Q, r = Nn t τ (y - x)} with hW
  have hbdd : BddAbove W := by
    refine ⟨4 * h, ?_⟩
    rintro r ⟨x, hx, y, hy, rfl⟩
    have a1 := abs_av_le t (y - x)
    have a2 := abs_bv_le t (y - x)
    have a3 := hdiam x hx y hy
    unfold Nn
    nlinarith [abs_nonneg (av t (y - x))]
  obtain ⟨x0, hx0, y0, hy0, hb⟩ := hbig
  set D := sSup W with hD
  have hle : ∀ x ∈ Q, ∀ y ∈ Q, Nn t τ (y - x) ≤ D := fun x hx y hy =>
    le_csSup hbdd ⟨x, hx, y, hy, rfl⟩
  have hD1 : τ * h / 8 ≤ D := hb.trans (hle _ hx0 _ hy0)
  have hDpos : 0 < D := lt_of_lt_of_le (by positivity) hD1
  obtain ⟨_, ⟨a, ha, b, hb', rfl⟩, hab⟩ := exists_lt_of_lt_csSup
    (⟨_, x0, hx0, y0, hy0, rfl⟩ : W.Nonempty) (show D / 2 < sSup W by rw [← hD]; linarith)
  have ann : ∀ x ∈ Q, μ {z ∈ Q | D / 4 ≤ Nn t τ (z - x)} ≤
      ENNReal.ofReal (2080 * M * η * (τ ^ 2 * h)) := by
    intro x hx
    have g := hgood x (hQA hx)
    refine annulus μ _ x (G x) h0 h1 hh hD1 hM hη hη1 g.strip ?_ g.dens ?_ ?_ ?_ ?_
    · rintro z ⟨hz, hz'⟩
      refine g.fib z (hQA hz) ?_
      rintro rfl
      simp [Nn, av, bv] at hz'
      linarith
    · exact fun z hz => hq x hx z hz.1
    · exact fun z hz => (abs_av_le _ _).trans (hdiam x hx z hz.1)
    · exact fun z hz => hz.2
    · exact fun z hz => hle x hx z hz.1
  have hsub : Q ⊆ {z ∈ Q | D / 4 ≤ Nn t τ (z - a)} ∪ {z ∈ Q | D / 4 ≤ Nn t τ (z - b)} := by
    intro z hz
    by_contra hcon
    simp only [mem_union, mem_ofPred_eq, not_or, not_and, not_le] at hcon
    have := Nn_tri (t := t) h0 b a z
    linarith [hcon.1 hz, hcon.2 hz]
  calc μ Q ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ _ := add_le_add (ann a ha) (ann b hb')
    _ = _ := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

lemma small_piece (μ : Measure V) (A : Set V) (G : V → Set ℝ) {t τ d M η : ℝ}
    (h0 : 0 < τ) (h1 : τ ≤ 1 / 2) (hM : 0 < M) (hη : 0 < η)
    (hη1 : η ≤ 1 / 10) (hηM : M * η ≤ 1 / 10 ^ 9)
    (hgood : ∀ x ∈ A, Good μ A (G x) t τ M η x)
    (hgraph : ∀ B ⊆ A, (∀ x ∈ B, ∀ y ∈ B, y ≠ x → τ ^ 2 / 1000 * ‖y - x‖ < |qv t τ (y - x)|) →
      μ B = 0)
    (hd : ∀ x ∈ A, ∀ y ∈ A, ‖y - x‖ ≤ d) :
    μ A ≤ ENNReal.ofReal (d / 2) := by
  set s := τ ^ 2 / 1000 with hs
  have hspos : 0 < s := by positivity
  have hs1 : s ≤ 1 := by rw [hs]; nlinarith
  set I : V → Set ℝ := fun x => (fun y => ‖y - x‖) '' {y ∈ A | |qv t τ (y - x)| ≤ s * ‖y - x‖}
  set h : V → ℝ := fun x => sSup (I x)
  have hbdd : ∀ x ∈ A, BddAbove (I x) := by
    rintro x hx; refine ⟨d, ?_⟩; rintro _ ⟨y, hy, rfl⟩; exact hd x hx y hy.1
  have hle : ∀ x ∈ A, ∀ y ∈ A, |qv t τ (y - x)| ≤ s * ‖y - x‖ → ‖y - x‖ ≤ h x :=
    fun x hx y hy hq => le_csSup (hbdd x hx) ⟨y, ⟨hy, hq⟩, rfl⟩
  have hne : ∀ x ∈ A, (I x).Nonempty := fun x hx => ⟨_, x, ⟨hx, by simp [qv, av]⟩, rfl⟩
  have hhd : ∀ x ∈ A, h x ≤ d := fun x hx => by
    refine csSup_le (hne x hx) ?_
    rintro _ ⟨y, hy, rfl⟩; exact hd x hx y hy.1
  have z1 : μ {x ∈ A | h x ≤ 0} = 0 := by
    refine hgraph _ (fun x hx => hx.1) ?_
    intro x hx y hy hxy
    by_contra hcon
    have := hle x hx.1 y hy.1 (not_lt.1 hcon)
    have h2 := norm_pos_iff.2 (sub_ne_zero.2 hxy)
    linarith [hx.2]
  have z2 : μ {x ∈ A | 0 < h x} ≤ ENNReal.ofReal (d / 2) := by
    rcases eq_empty_or_nonempty {x ∈ A | 0 < h x} with he | ⟨x0, hx0, hx0'⟩
    · rw [he]; simp
    have hdpos : 0 < d := hx0'.trans_le (hhd _ hx0)
    have main := vitali_count μ {x ∈ A | 0 < h x} (qv t τ) (fun x => s * h x / 5) d
      (closedBall (qv t τ x0) (3 * d)) measurableSet_closedBall
      (ENNReal.ofReal (2.08e7 * M * η)) ?_ ?_ ?_
    · refine main.trans ?_
      rw [Real.volume_closedBall, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      calc 2.08e7 * M * η * (2 * (3 * d)) = (M * η) * (1.248e8 * d) := by ring
        _ ≤ 1 / 10 ^ 9 * (1.248e8 * d) := by gcongr
        _ ≤ d / 2 := by linarith
    · rintro x ⟨hx, hx'⟩
      refine ⟨by positivity, ?_⟩
      have := hhd x hx
      nlinarith
    · rintro x ⟨hx, hx'⟩
      have k1 := hhd x hx
      have k2 : s * h x / 5 ≤ d := by nlinarith
      have hsub : ball (qv t τ x) (s * h x / 5) ⊆ closedBall (qv t τ x0) (3 * d) := by
        intro y hy
        rw [mem_ball, Real.dist_eq] at hy
        rw [mem_closedBall, Real.dist_eq]
        have k3 := abs_qv_le t τ (x - x0)
        rw [qv_sub] at k3
        have k4 := hd x0 hx0 x hx
        have := abs_add_le (y - qv t τ x) (qv t τ x - qv t τ x0)
        rw [sub_add_sub_cancel] at this
        linarith
      rw [inter_eq_right.2 hsub, Real.volume_ball]
      apply ENNReal.ofReal_le_ofReal
      have : 0 < s * h x / 5 := by positivity
      linarith
    · rintro x ⟨hx, hx'⟩
      set Q : Set V := {y ∈ A | |qv t τ y - qv t τ x| ≤ s * h x} with hQ
      have hQd : ∀ y ∈ Q, ‖y - x‖ ≤ h x := by
        rintro y ⟨hy, hy'⟩
        by_contra hcon
        rw [not_le] at hcon
        refine absurd (hle x hx y hy ?_) (not_le.2 hcon)
        rw [qv_sub]
        exact hy'.trans (by gcongr)
      have hmass := slab_mass μ A Q G (t := t) h0 h1 hx' hM hη hη1 (fun y hy => hy.1) hgood ?_ ?_ ?_
      · refine (measure_mono (t := Q) ?_).trans (hmass.trans ?_)
        · rintro y ⟨hy, hy'⟩
          exact ⟨hy.1, by linarith⟩
        · rw [← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          rw [hs]; apply le_of_eq; ring
      · intro y hy z hz
        have a1 := hQd y hy
        have a2 := hQd z hz
        have := norm_sub_le (z - x) (y - x)
        rw [sub_sub_sub_cancel_right] at this
        linarith
      · intro y hy z hz
        have a1 := hy.2
        have a2 := hz.2
        have := abs_sub (qv t τ z - qv t τ x) (qv t τ y - qv t τ x)
        rw [sub_sub_sub_cancel_right] at this
        rw [qv_sub]
        have e : 2 * (τ ^ 2 / 1000 * h x) = s * h x + s * h x := by rw [hs]; ring
        rw [e]
        exact this.trans (add_le_add a2 a1)
      · obtain ⟨_, ⟨y, ⟨hy, hyq⟩, rfl⟩, hyh⟩ := exists_lt_of_lt_csSup (hne x hx)
          (show h x / 2 < sSup (I x) by change h x / 2 < h x; linarith)
        have k0 := hle x hx y hy hyq
        have k1 : |qv t τ (y - x)| ≤ s * h x := hyq.trans (by gcongr)
        refine ⟨x, ⟨hx, by simp; positivity⟩, y, ⟨hy, by rw [← qv_sub]; exact k1⟩, ?_⟩
        have k2 := norm_le_abv t (y - x)
        have k3 : |(y - x) 2| ≤ |qv t τ (y - x)| + |av t (y - x)| := by
          have e : (y - x) 2 = qv t τ (y - x) - av t (y - x) * Real.cos τ := by unfold qv; ring
          rw [e]
          refine (abs_sub _ _).trans ?_
          rw [abs_mul]
          gcongr
          exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one τ)
        have k4 : s ≤ 1 / 8 := by rw [hs]; nlinarith
        have k5 : s * h x ≤ 1 / 8 * h x := by gcongr
        dsimp only at hyh
        have k6 : h x / 4 ≤ 2 * |av t (y - x)| + |bv t (y - x)| := by linarith
        unfold Nn
        nlinarith [abs_nonneg (av t (y - x)), abs_nonneg (bv t (y - x))]
  calc μ A ≤ μ ({x ∈ A | h x ≤ 0} ∪ {x ∈ A | 0 < h x}) :=
        measure_mono fun x hx => (le_or_gt (h x) 0).imp (fun k => ⟨hx, k⟩) (fun k => ⟨hx, k⟩)
    _ ≤ _ := measure_union_le _ _
    _ ≤ _ := by rw [z1, zero_add]; exact z2
