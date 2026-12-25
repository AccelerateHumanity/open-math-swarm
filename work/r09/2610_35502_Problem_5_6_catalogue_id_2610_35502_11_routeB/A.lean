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
