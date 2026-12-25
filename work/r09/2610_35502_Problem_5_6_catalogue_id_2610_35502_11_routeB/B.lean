
/-- Three-dimensional Euclidean space. -/
abbrev V := EuclideanSpace ℝ (Fin 3)

/-- unnormalised projection, angle in radians -/
noncomputable def P (θ : ℝ) (v : V) : ℝ := v 0 * Real.cos θ + v 1 * Real.sin θ + v 2
noncomputable def av (t : ℝ) (v : V) : ℝ := v 0 * Real.cos t + v 1 * Real.sin t
noncomputable def bv (t : ℝ) (v : V) : ℝ := -v 0 * Real.sin t + v 1 * Real.cos t
noncomputable def qv (t τ : ℝ) (v : V) : ℝ := av t v * Real.cos τ + v 2

lemma P_eq (t τ φ : ℝ) (v : V) : P (t + φ) v = F τ (qv t τ v) (av t v) (bv t v) φ := by
  simp only [P, F, qv, av, bv, Real.cos_add, Real.sin_add]; ring

lemma norm_sq_V (v : V) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]

lemma ab_sq (t : ℝ) (v : V) : av t v ^ 2 + bv t v ^ 2 + v 2 ^ 2 = ‖v‖ ^ 2 := by
  rw [norm_sq_V]; unfold av bv
  linear_combination (v 0 ^ 2 + v 1 ^ 2) * Real.sin_sq_add_cos_sq t

lemma abs_av_le (t : ℝ) (v : V) : |av t v| ≤ ‖v‖ :=
  abs_le_of_sq_le_sq (by nlinarith [ab_sq t v, sq_nonneg (bv t v), sq_nonneg (v 2)]) (norm_nonneg _)
lemma abs_bv_le (t : ℝ) (v : V) : |bv t v| ≤ ‖v‖ :=
  abs_le_of_sq_le_sq (by nlinarith [ab_sq t v, sq_nonneg (av t v), sq_nonneg (v 2)]) (norm_nonneg _)
lemma abs_v2_le (v : V) : |v 2| ≤ ‖v‖ :=
  abs_le_of_sq_le_sq (by nlinarith [ab_sq 0 v, sq_nonneg (av 0 v), sq_nonneg (bv 0 v)])
    (norm_nonneg _)
lemma norm_le_abv (t : ℝ) (v : V) : ‖v‖ ≤ |av t v| + |bv t v| + |v 2| := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [← ab_sq t v, ← sq_abs (av t v), ← sq_abs (bv t v), ← sq_abs (v 2)]
  nlinarith [mul_nonneg (abs_nonneg (av t v)) (abs_nonneg (bv t v)),
    mul_nonneg (abs_nonneg (av t v)) (abs_nonneg (v 2)),
    mul_nonneg (abs_nonneg (bv t v)) (abs_nonneg (v 2))]

lemma abs_qv_le (t τ : ℝ) (v : V) : |qv t τ v| ≤ 2 * ‖v‖ := by
  unfold qv
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  nlinarith [abs_av_le t v, abs_v2_le v, Real.abs_cos_le_one τ, abs_nonneg (av t v),
    abs_nonneg (Real.cos τ)]

lemma abs_P_le (t : ℝ) (v : V) : |P t v| ≤ 2 * ‖v‖ := by
  have := abs_qv_le t 0 v
  simpa [qv, av, P] using this

lemma qv_sub (t τ : ℝ) (v w : V) : qv t τ (v - w) = qv t τ v - qv t τ w := by
  simp [qv, av]; ring
lemma av_sub (t : ℝ) (v w : V) : av t (v - w) = av t v - av t w := by simp [av]; ring
lemma bv_sub (t : ℝ) (v w : V) : bv t (v - w) = bv t v - bv t w := by simp [bv]; ring
lemma P_sub (t : ℝ) (v w : V) : P t (v - w) = P t v - P t w := by simp [P]; ring

lemma annulus (μ : Measure V) (S : Set V) (x : V) (G : Set ℝ) {t τ h D M η : ℝ}
    (h0 : 0 < τ) (h1 : τ ≤ 1 / 2) (hh : 0 < h) (hD : τ * h / 8 ≤ D) (hM : 0 < M) (hη : 0 < η)
    (hη1 : η ≤ 1 / 10)
    (hstrip : ∀ θ ∈ G, ∀ l > 0, μ {z | |P θ (z - x)| < l} ≤ ENNReal.ofReal (M * l))
    (hfib : ∀ z ∈ S, ∀ θ ∈ G, P θ (z - x) ≠ 0)
    (hdens : ∀ u, 0 < u → u ≤ 2 * τ → volume (closedBall t u \ G) ≤ ENNReal.ofReal (η * u))
    (hq : ∀ z ∈ S, |qv t τ (z - x)| ≤ 2 * (τ ^ 2 / 1000 * h))
    (ha : ∀ z ∈ S, |av t (z - x)| ≤ 2 * h)
    (hN : ∀ z ∈ S, D / 4 ≤ |bv t (z - x)| + τ * |av t (z - x)|)
    (hN' : ∀ z ∈ S, |bv t (z - x)| + τ * |av t (z - x)| ≤ D) :
    μ S ≤ ENNReal.ofReal (2080 * M * η * (τ ^ 2 * h)) := by
  have hDpos : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hz : ∀ z, z ∈ S → ∃ φ, |φ| ≤ 2 * τ ∧ |φ| ≤ 80 * τ ^ 2 * h / D ∧
      F τ (qv t τ (z - x)) (av t (z - x)) (bv t (z - x)) φ = 0 := fun z hz =>
    zero_exists h0 h1 hh (hq z hz) (ha z hz) hD (hN z hz)
  choose! φ hφ1 hφ2 hφ3 using hz
  set u := min (2 * τ) (80 * τ ^ 2 * h / D) with hu
  have hupos : 0 < u := lt_min (by positivity) (by positivity)
  have hu1 : u ≤ 2 * τ := min_le_left _ _
  have hu2 : D * u ≤ 80 * τ ^ 2 * h := by
    have : u ≤ 80 * τ ^ 2 * h / D := min_le_right _ _
    rw [le_div_iff₀ hDpos] at this; linarith
  obtain ⟨O, hOsub, hOo, hOv⟩ := (closedBall t u \ G).exists_isOpen_le_add volume
    (ε := ENNReal.ofReal (η * u)) (by simpa using by positivity)
  have hOv' : volume O ≤ ENNReal.ofReal (2 * η * u) := by
    refine hOv.trans ((add_le_add_left (hdens u hupos hu1) _).trans ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal; linarith
  set K := closedBall t u \ O with hK
  have hKc : IsCompact K := (isCompact_closedBall t u).diff hOo
  have hKne : K.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty, hK, sdiff_eq_empty] at hne
    have := (measure_mono hne).trans hOv'
    rw [Real.volume_closedBall, ENNReal.ofReal_le_ofReal_iff (by positivity)] at this
    nlinarith
  have hKG : ∀ e ∈ K, e ∈ G := fun e he => by
    by_contra hG
    exact he.2 (hOsub ⟨he.1, hG⟩)
  have hmem : ∀ z ∈ S, t + φ z ∈ closedBall t u := fun z hz => by
    rw [mem_closedBall, Real.dist_eq, add_sub_cancel_left]
    exact le_min (hφ1 z hz) (hφ2 z hz)
  have hr0 : ∀ z ∈ S, 0 < infDist (t + φ z) K := fun z hz => by
    rw [← hKc.isClosed.notMem_iff_infDist_pos hKne]
    intro hk
    refine hfib z hz _ (hKG _ hk) ?_
    rw [P_eq t τ, hφ3 z hz]
  have hB : ∀ z ∈ S, ∃ e ∈ K, infDist (t + φ z) K = |t + φ z - e| := fun z hz => by
    obtain ⟨e, he, h⟩ := hKc.exists_infDist_eq_dist hKne (t + φ z)
    exact ⟨e, he, by rw [h, Real.dist_eq]⟩
  have main := vitali_count μ S (fun z => t + φ z) (fun z => infDist (t + φ z) K) (2 * u)
    (O ∩ closedBall t u) (hOo.measurableSet.inter measurableSet_closedBall)
    (ENNReal.ofReal (13 * M * D)) ?_ ?_ ?_
  · refine main.trans ?_
    calc _ ≤ ENNReal.ofReal (13 * M * D) * ENNReal.ofReal (2 * η * u) := by
          gcongr; exact (measure_mono inter_subset_left).trans hOv'
      _ = ENNReal.ofReal (13 * M * D * (2 * η * u)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
      _ ≤ _ := by
          apply ENNReal.ofReal_le_ofReal
          calc 13 * M * D * (2 * η * u) = 26 * M * η * (D * u) := by ring
            _ ≤ 26 * M * η * (80 * τ ^ 2 * h) := by gcongr
            _ = _ := by ring
  · intro z hz
    refine ⟨hr0 z hz, ?_⟩
    obtain ⟨e, he, h⟩ := hB z hz
    have a1 := hmem z hz
    have a2 := he.1
    rw [mem_closedBall, Real.dist_eq, abs_le] at a1 a2
    rw [h, abs_le]; constructor <;> linarith
  · intro z hz
    obtain ⟨e, he, h⟩ := hB z hz
    have a1 := hmem z hz
    have a2 := he.1
    rw [mem_closedBall, Real.dist_eq, abs_le] at a1 a2
    have hsub : Ioo (min (t + φ z) e) (max (t + φ z) e) ⊆
        O ∩ closedBall t u ∩ ball (t + φ z) (infDist (t + φ z) K) := by
      intro y hy
      have b1 : y ∈ ball (t + φ z) (infDist (t + φ z) K) := by
        rw [h, mem_ball, Real.dist_eq]
        rcases le_total (t + φ z) e with hc | hc
        · rw [min_eq_left hc, max_eq_right hc] at hy
          rw [abs_of_pos (by linarith [hy.1]), abs_of_nonpos (by linarith)]; linarith [hy.2]
        · rw [min_eq_right hc, max_eq_left hc] at hy
          rw [abs_of_neg (by linarith [hy.2]), abs_of_nonneg (by linarith)]; linarith [hy.1]
      have b2 : y ∈ closedBall t u := by
        rw [mem_closedBall, Real.dist_eq, abs_le]
        have c1 := le_min (show t - u ≤ t + φ z by linarith) (show t - u ≤ e by linarith)
        have c2 := max_le (show t + φ z ≤ t + u by linarith) (show e ≤ t + u by linarith)
        constructor <;> linarith [hy.1, hy.2]
      refine ⟨⟨?_, b2⟩, b1⟩
      by_contra hO
      have := infDist_le_dist_of_mem (x := t + φ z) (show y ∈ K from ⟨b2, hO⟩)
      rw [mem_ball, dist_comm] at b1
      linarith
    refine le_trans ?_ (measure_mono hsub)
    rw [Real.volume_Ioo, max_sub_min_eq_abs, h, abs_sub_comm]
  · intro z hz
    obtain ⟨e, he, h⟩ := hB z hz
    have hr := hr0 z hz
    set r := infDist (t + φ z) K with hrdef
    have he1 : |e - t| ≤ 2 * τ := by
      have := he.1; rw [mem_closedBall, Real.dist_eq] at this; linarith
    refine (measure_mono (t := {y | |P e (y - x)| < 13 * D * r}) ?_).trans
      ((hstrip e (hKG e he) _ (by positivity)).trans ?_)
    · rintro y ⟨hy, hy'⟩
      have k := F_lip (hφ1 y hy) he1 (hN' y hy) (hφ3 y hy)
      rw [← P_eq, add_sub_cancel] at k
      have k2 : |e - t - φ y| ≤ 6 * r := by
        have : e - t - φ y = -((t + φ y) - (t + φ z)) - (t + φ z - e) := by ring
        rw [this]
        refine (abs_sub _ _).trans ?_
        rw [abs_neg, ← h]
        linarith
      show |P e (y - x)| < 13 * D * r
      calc _ ≤ 2 * D * |e - t - φ y| := k
        _ ≤ 2 * D * (6 * r) := by gcongr
        _ < _ := by nlinarith [mul_pos hDpos hr]
    · rw [← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal; linarith
