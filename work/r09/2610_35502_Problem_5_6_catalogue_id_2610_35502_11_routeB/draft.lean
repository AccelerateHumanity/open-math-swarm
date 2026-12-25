import Mathlib
open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal
namespace Swarm

lemma vitali_count {X : Type*} [MeasurableSpace X] (μ : Measure X) (S : Set X) (f r : X → ℝ)
    (R : ℝ) (T : Set ℝ) (hTm : MeasurableSet T) (β : ℝ≥0∞)
    (hr : ∀ x ∈ S, 0 < r x ∧ r x ≤ R)
    (hT : ∀ x ∈ S, ENNReal.ofReal (r x) ≤ volume (T ∩ ball (f x) (r x)))
    (hμ : ∀ x ∈ S, μ {y ∈ S | |f y - f x| ≤ 5 * r x} ≤ β * ENNReal.ofReal (r x)) :
    μ S ≤ β * volume T := by
  obtain ⟨u, huS, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    S f r R (fun a ha => (hr a ha).2) 5 (by norm_num)
  have hdisj' : u.PairwiseDisjoint fun a => ball (f a) (r a) :=
    hdisj.mono fun a => ball_subset_closedBall
  have huc : u.Countable := hdisj'.countable_of_isOpen (fun a _ => isOpen_ball)
    (fun a ha => nonempty_ball.2 (hr a (huS ha)).1)
  have hsub : S ⊆ ⋃ x ∈ u, {y ∈ S | |f y - f x| ≤ 5 * r x} := by
    intro y hy
    obtain ⟨b, hb, hb'⟩ := hcov y hy
    have := hb' (mem_closedBall_self (hr y hy).1.le)
    rw [mem_closedBall, Real.dist_eq] at this
    exact mem_biUnion hb ⟨hy, this⟩
  calc μ S ≤ μ (⋃ x ∈ u, {y ∈ S | |f y - f x| ≤ 5 * r x}) := measure_mono hsub
    _ ≤ ∑' x : u, μ {y ∈ S | |f y - f x| ≤ 5 * r x} := measure_biUnion_le μ huc _
    _ ≤ ∑' x : u, β * volume (T ∩ ball (f x) (r x)) := by
        refine tsum_le_tsum fun x => (hμ x (huS x.2)).trans ?_
        gcongr
        exact hT x (huS x.2)
    _ = β * ∑' x : u, volume (T ∩ ball (f x) (r x)) := ENNReal.tsum_mul_left
    _ = β * volume (⋃ x ∈ u, T ∩ ball (f x) (r x)) := by
        rw [measure_biUnion huc]
        · exact hdisj'.mono fun a => inter_subset_right
        · intro x _; exact hTm.inter measurableSet_ball
    _ ≤ β * volume T := by
        gcongr
        exact iUnion₂_subset fun x _ => inter_subset_left

/-- the profile function -/
noncomputable def F (τ q a b φ : ℝ) : ℝ := q + a * (Real.cos φ - Real.cos τ) + b * Real.sin φ

lemma F_cont (τ q a b : ℝ) : Continuous (F τ q a b) := by unfold F; fun_prop

lemma zero_of_mul (f : ℝ → ℝ) (hf : Continuous f) {A x y : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ A)
    (h1 : f x ≤ 0) (h2 : 0 ≤ f y) : ∃ φ, |φ| ≤ A ∧ f φ = 0 := by
  have := (isPreconnected_Icc (a := -A) (b := A)).intermediate_value
    (abs_le.1 hx) (abs_le.1 hy) hf.continuousOn ⟨h1, h2⟩
  obtain ⟨φ, hφ, h⟩ := this
  exact ⟨φ, abs_le.2 hφ, h⟩

lemma cos_facts {τ : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1 / 2) :
    τ / 2 ≤ Real.sin τ ∧ 4 / 10 * τ ^ 2 ≤ 1 - Real.cos τ ∧
      6 / 10 * τ ^ 2 ≤ Real.cos τ - Real.cos (2 * τ) := by
  have e1 := Real.sin_gt_sub_cube h0
  have e2 := Real.sin_gt_sub_cube (x := τ / 2) (by linarith)
  have hs1 : 15 / 16 * τ ≤ Real.sin τ := by nlinarith [mul_pos h0 h0]
  have hs2 : 15 / 32 * τ ≤ Real.sin (τ / 2) := by nlinarith [mul_pos h0 h0]
  have c1 : Real.cos τ = 1 - 2 * Real.sin (τ / 2) ^ 2 := by
    have := Real.cos_two_mul (τ / 2)
    have h' := Real.sin_sq_add_cos_sq (τ / 2)
    rw [show 2 * (τ / 2) = τ by ring] at this
    linarith
  have c2 : Real.cos (2 * τ) = 1 - 2 * Real.sin τ ^ 2 := by
    have := Real.cos_two_mul τ
    have h' := Real.sin_sq_add_cos_sq τ
    linarith
  have c3 := Real.one_sub_sq_div_two_le_cos (x := τ)
  refine ⟨by linarith, ?_, ?_⟩
  · rw [c1]; nlinarith
  · rw [c2]; nlinarith

lemma zero_exists {τ q a b h D : ℝ} (h0 : 0 < τ) (h1 : τ ≤ 1 / 2) (hh : 0 < h)
    (hq : |q| ≤ 2 * (τ ^ 2 / 1000 * h)) (ha : |a| ≤ 2 * h) (hD : τ * h / 8 ≤ D)
    (hN : D / 4 ≤ |b| + τ * |a|) :
    ∃ φ, |φ| ≤ 2 * τ ∧ |φ| ≤ 80 * τ ^ 2 * h / D ∧ F τ q a b φ = 0 := by
  obtain ⟨s1, s2, s3⟩ := cos_facts h0 h1
  have hth : 0 < τ ^ 2 * h := by positivity
  have hDpos : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hq' := abs_le.1 hq
  have key : ∃ φ, |φ| ≤ 2 * τ ∧ F τ q a b φ = 0 := by
    rcases le_total (D / 8) |b| with hb | hb
    · have hb1 : τ ^ 2 * h / 128 ≤ |b| * Real.sin τ := by
        have : τ * h / 64 ≤ |b| := by linarith
        calc τ ^ 2 * h / 128 = (τ * h / 64) * (τ / 2) := by ring
          _ ≤ _ := by gcongr
      have t1 : |(-τ)| ≤ 2 * τ := by rw [abs_neg, abs_of_pos h0]; linarith
      have t2 : |τ| ≤ 2 * τ := by rw [abs_of_pos h0]; linarith
      have f1 : F τ q a b (-τ) = q - b * Real.sin τ := by simp [F]; ring
      have f2 : F τ q a b τ = q + b * Real.sin τ := by simp [F]
      rcases abs_cases b with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at hb1
      · exact zero_of_mul _ (F_cont _ _ _ _) t1 t2 (by rw [f1]; linarith) (by rw [f2]; linarith)
      · exact zero_of_mul _ (F_cont _ _ _ _) t2 t1 (by rw [f2]; linarith) (by rw [f1]; linarith)
    · have ha1 : h / 64 ≤ |a| := by
        have : τ * (h / 64) ≤ τ * |a| := by linarith
        exact le_of_mul_le_mul_left this h0
      have g1 : τ ^ 2 * h / 160 ≤ |a| * (1 - Real.cos τ) := by
        calc τ ^ 2 * h / 160 = (h / 64) * (4 / 10 * τ ^ 2) := by ring
          _ ≤ _ := by gcongr
      have g2 : τ ^ 2 * h / 160 ≤ |a| * (Real.cos τ - Real.cos (2 * τ)) := by
        calc τ ^ 2 * h / 160 ≤ (h / 64) * (6 / 10 * τ ^ 2) := by linarith
          _ ≤ _ := by gcongr
      have t0 : |(0 : ℝ)| ≤ 2 * τ := by rw [abs_zero]; linarith
      have t1 : |(-(2 * τ))| ≤ 2 * τ := by rw [abs_neg, abs_of_pos (by linarith)]
      have t2 : |2 * τ| ≤ 2 * τ := by rw [abs_of_pos (by linarith)]
      have f0 : F τ q a b 0 = q + a * (1 - Real.cos τ) := by simp [F]
      have f1 : F τ q a b (-(2 * τ)) = q - a * (Real.cos τ - Real.cos (2 * τ))
          - b * Real.sin (2 * τ) := by simp only [F, Real.cos_neg, Real.sin_neg]; ring
      have f2 : F τ q a b (2 * τ) = q - a * (Real.cos τ - Real.cos (2 * τ))
          + b * Real.sin (2 * τ) := by simp only [F]; ring
      rcases abs_cases a with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at g1 g2
      · rcases le_total 0 (b * Real.sin (2 * τ)) with hs | hs
        · exact zero_of_mul _ (F_cont _ _ _ _) t1 t0 (by rw [f1]; linarith) (by rw [f0]; linarith)
        · exact zero_of_mul _ (F_cont _ _ _ _) t2 t0 (by rw [f2]; linarith) (by rw [f0]; linarith)
      · rcases le_total 0 (b * Real.sin (2 * τ)) with hs | hs
        · exact zero_of_mul _ (F_cont _ _ _ _) t0 t2 (by rw [f0]; linarith) (by rw [f2]; linarith)
        · exact zero_of_mul _ (F_cont _ _ _ _) t0 t1 (by rw [f0]; linarith) (by rw [f1]; linarith)
  obtain ⟨φ, hφ, hz⟩ := key
  refine ⟨φ, hφ, ?_, hz⟩
  rw [le_div_iff₀ hDpos]
  have hφ1 : |φ| ≤ 1 := by linarith
  have hsin : |φ| / 2 ≤ |Real.sin φ| := by
    have := Real.mul_abs_le_abs_sin (x := φ) (by linarith [Real.pi_gt_three])
    have h2 : (1 : ℝ) / 2 ≤ 2 / Real.pi := by
      rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_le_four]
    nlinarith [abs_nonneg φ]
  have hcos : |Real.cos φ - Real.cos τ| ≤ 2 * τ ^ 2 := by
    have a1 := Real.one_sub_sq_div_two_le_cos (x := φ)
    have a2 := Real.one_sub_sq_div_two_le_cos (x := τ)
    have a3 := Real.cos_le_one φ
    have a4 := Real.cos_le_one τ
    have a5 : φ ^ 2 ≤ (2 * τ) ^ 2 := by rw [← sq_abs φ]; gcongr
    rw [abs_le]; constructor <;> nlinarith
  have hbs : |b| * |Real.sin φ| ≤ 5 * (τ ^ 2 * h) := by
    have : b * Real.sin φ = -(q + a * (Real.cos φ - Real.cos τ)) := by
      unfold F at hz; linarith
    rw [← abs_mul, this, abs_neg]
    calc _ ≤ |q| + |a| * |Real.cos φ - Real.cos τ| := by rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ 2 * (τ ^ 2 / 1000 * h) + 2 * h * (2 * τ ^ 2) := by gcongr
      _ ≤ _ := by linarith
  have hbφ : |b| * |φ| ≤ 10 * (τ ^ 2 * h) := by nlinarith [abs_nonneg b]
  rcases le_total (D / 8) |b| with hb | hb
  · nlinarith [abs_nonneg φ]
  · have : D ≤ 16 * (τ * h) := by nlinarith
    calc |φ| * D ≤ (2 * τ) * (16 * (τ * h)) := by gcongr
      _ ≤ _ := by linarith

lemma F_lip {τ q a b D x y : ℝ} (hx : |x| ≤ 2 * τ) (hy : |y| ≤ 2 * τ)
    (hN : |b| + τ * |a| ≤ D) (hz : F τ q a b x = 0) : |F τ q a b y| ≤ 2 * D * |y - x| := by
  have hd : ∀ t ∈ Icc (-(2 * τ)) (2 * τ),
      HasDerivWithinAt (F τ q a b) (-a * Real.sin t + b * Real.cos t) (Icc (-(2 * τ)) (2 * τ)) t := by
    intro t _
    refine HasDerivAt.hasDerivWithinAt ?_
    have h1 := (((Real.hasDerivAt_cos t).sub_const (Real.cos τ)).const_mul a).const_add q
    have h2 := (Real.hasDerivAt_sin t).const_mul b
    exact (show HasDerivAt (F τ q a b) _ t from h1.add h2).congr_deriv (by ring)
  have := (convex_Icc (-(2 * τ)) (2 * τ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C := 2 * D) hd ?_ (abs_le.1 hx) (abs_le.1 hy)
  · simpa [hz, Real.norm_eq_abs] using this
  · intro t ht
    have ht' : |t| ≤ 2 * τ := abs_le.2 ht
    have s : |Real.sin t| ≤ 2 * τ := (Real.abs_sin_le_abs).trans ht'
    have c := Real.abs_cos_le_one t
    calc |(-a * Real.sin t + b * Real.cos t)| ≤ |a| * |Real.sin t| + |b| * |Real.cos t| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul, abs_neg]
      _ ≤ |a| * (2 * τ) + |b| * 1 := by gcongr
      _ ≤ 2 * D := by linarith [abs_nonneg b]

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
end Swarm
