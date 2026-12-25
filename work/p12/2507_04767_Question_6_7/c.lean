
/-! ### Averaging a step kernel over the tangent angles of the curve -/

lemma avg_deriv {K : Type*} [RCLike K] {F F' : ℝ → K} (hF : ∀ x, HasDerivAt F (F' x) x)
    (hF'c : Continuous F') {Θ : ℝ → ℝ} (hΘ : Monotone Θ) {w : ℝ → K} (hw : Measurable w)
    (hw1 : ∀ q, ‖w q‖ ≤ 1) (φ : ℝ) :
    HasDerivAt (fun φ => ∫ q in (0:ℝ)..1, F (φ - Θ q) * w q)
      (∫ q in (0:ℝ)..1, F' (φ - Θ q) * w q) φ := by
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun x => (hF x).continuousAt
  have hΘm : Measurable Θ := hΘ.measurable
  have hmem : ∀ q ∈ uIoc (0:ℝ) 1, ∀ x ∈ Metric.ball φ 1,
      x - Θ q ∈ Icc (φ - 1 - Θ 1) (φ + 1 - Θ 0) := by
    intro q hq x hx
    rw [uIoc_of_le zero_le_one] at hq
    rw [Real.ball_eq_Ioo] at hx
    have h1 := hΘ hq.1.le
    have h2 := hΘ hq.2
    constructor <;> linarith [hx.1, hx.2]
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (φ - 1 - Θ 1) (φ + 1 - Θ 0)) hF'c.continuousOn
  obtain ⟨B', hB'⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (φ - 1 - Θ 1) (φ + 1 - Θ 0)) hFc.continuousOn
  have hmeas : ∀ (G : ℝ → K), Continuous G → ∀ x : ℝ,
      Measurable (fun q => G (x - Θ q) * w q) := fun G hG x =>
    (hG.measurable.comp (measurable_const.sub hΘm)).mul hw
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x q => F (x - Θ q) * w q) (F' := fun x q => F' (x - Θ q) * w q)
    (bound := fun _ => B) (Metric.ball_mem_nhds φ one_pos) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun x => (hmeas F hFc x).aestronglyMeasurable
  · rw [intervalIntegrable_iff]
    refine IntegrableOn.of_bound (by simp) (hmeas F hFc φ).aestronglyMeasurable B' ?_
    refine (ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun q hq => ?_)
    rw [norm_mul]
    have h1 := hB' _ (hmem q hq φ (Metric.mem_ball_self one_pos))
    exact (mul_le_of_le_one_right (norm_nonneg _) (hw1 q)).trans h1
  · exact (hmeas F' hF'c φ).aestronglyMeasurable
  · refine Eventually.of_forall fun q hq x hx => ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hw1 q)).trans (hB _ (hmem q hq x hx))
  · exact intervalIntegrable_const
  · refine Eventually.of_forall fun q _ x _ => ?_
    exact ((hF (x - Θ q)).comp_sub_const x (Θ q)).mul_const (w q)

lemma avg_smooth {K : Type*} [RCLike K] {Θ : ℝ → ℝ} (hΘ : Monotone Θ) {w : ℝ → K}
    (hw : Measurable w) (hw1 : ∀ q, ‖w q‖ ≤ 1) {F : ℝ → K} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun φ => ∫ q in (0:ℝ)..1, F (φ - Θ q) * w q) := by
  have hd : ∀ F : ℝ → K, ContDiff ℝ ∞ F → ∀ φ,
      HasDerivAt (fun φ => ∫ q in (0:ℝ)..1, F (φ - Θ q) * w q)
        (∫ q in (0:ℝ)..1, deriv F (φ - Θ q) * w q) φ := fun F hF φ =>
    avg_deriv (fun x => (hF.differentiable (by simp) x).hasDerivAt)
      (hF.continuous_deriv (by simp)) hΘ hw hw1 φ
  rw [contDiff_infty]
  intro n
  induction n generalizing F with
  | zero =>
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun x => (hd F hF x).continuousAt)
  | succ n ih =>
    push_cast
    rw [contDiff_succ_iff_deriv]
    refine ⟨fun x => (hd F hF x).differentiableAt, by simp, ?_⟩
    rw [show deriv (fun φ => ∫ q in (0:ℝ)..1, F (φ - Θ q) * w q) =
      fun φ => ∫ q in (0:ℝ)..1, deriv F (φ - Θ q) * w q from funext fun x => (hd F hF x).deriv]
    exact ih (contDiff_infty_iff_deriv.1 hF).2

/-- A smooth increasing step function with `E (x + 2π) = E x + 1`. -/
structure Ker (E : ℝ → ℝ) : Prop where
  Es : ContDiff ℝ ∞ E
  Ed : ∀ x, 0 < deriv E x
  Ep : ∀ x, E (x + 2 * Real.pi) = E x + 1

/-- The primitive of `E' e`. -/
noncomputable def Q (E : ℝ → ℝ) (x : ℝ) : ℂ := ∫ u in (0:ℝ)..x, ((deriv E u : ℝ) : ℂ) * e u

/-- The averaged arc-length function. -/
noncomputable def avS (Θ E : ℝ → ℝ) (φ : ℝ) : ℝ := ∫ q in (0:ℝ)..1, E (φ - Θ q) * 1

/-- The averaged boundary point. -/
noncomputable def avP (Θ E : ℝ → ℝ) (φ : ℝ) : ℂ := ∫ q in (0:ℝ)..1, Q E (φ - Θ q) * e (Θ q)

lemma Ker.contd {E} (h : Ker E) : ContDiff ℝ ∞ (fun u => ((deriv E u : ℝ) : ℂ) * e u) :=
  (Complex.ofRealCLM.contDiff.comp (contDiff_infty_iff_deriv.1 h.Es).2).mul e_contDiff

lemma Ker.Qd {E} (h : Ker E) (x : ℝ) : HasDerivAt (Q E) (((deriv E x : ℝ) : ℂ) * e x) x :=
  intervalIntegral.integral_hasDerivAt_right (h.contd.continuous.intervalIntegrable _ _)
    h.contd.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
    h.contd.continuous.continuousAt

lemma Ker.Qs {E} (h : Ker E) : ContDiff ℝ ∞ (Q E) := by
  rw [contDiff_infty_iff_deriv]
  refine ⟨fun x => (h.Qd x).differentiableAt, ?_⟩
  rw [show deriv (Q E) = _ from funext fun x => (h.Qd x).deriv]
  exact h.contd

lemma Ker.dp {E} (h : Ker E) (x : ℝ) : deriv E (x + 2 * Real.pi) = deriv E x := by
  have h1 := ((h.Es.differentiable (by simp) (x + 2 * Real.pi)).hasDerivAt).comp_add_const x
    (2 * Real.pi)
  have h2 := ((h.Es.differentiable (by simp) x).hasDerivAt).add_const 1
  have h3 : (fun x => E (x + 2 * Real.pi)) = fun x => E x + 1 := funext h.Ep
  rw [h3] at h1
  exact h1.unique h2

lemma Ker.Qp {E} (h : Ker E) (x : ℝ) :
    Q E (x + 2 * Real.pi) = Q E x + Q E (2 * Real.pi) := by
  have hd : ∀ x, HasDerivAt (fun x => Q E (x + 2 * Real.pi) - Q E x) 0 x := by
    intro x
    have := ((h.Qd (x + 2 * Real.pi)).comp_add_const x (2 * Real.pi)).sub (h.Qd x)
    refine this.congr_deriv ?_
    rw [h.dp, e_two_pi, sub_self]
  have := is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) x 0
  have h0 : Q E 0 = 0 := by simp [Q]
  simp only [zero_add, h0, sub_zero] at this
  rw [← this]; ring

lemma avg_ii {K : Type*} [RCLike K] {Θ : ℝ → ℝ} (hΘ : Monotone Θ) {w : ℝ → K}
    (hw : Measurable w) (hw1 : ∀ q, ‖w q‖ ≤ 1) {F : ℝ → K} (hF : Continuous F) (φ a b : ℝ) :
    IntervalIntegrable (fun q => F (φ - Θ q) * w q) volume a b := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (φ - Θ (max a b)) (φ - Θ (min a b))) hF.continuousOn
  rw [intervalIntegrable_iff]
  refine IntegrableOn.of_bound (by simp)
    ((hF.measurable.comp (measurable_const.sub hΘ.measurable)).mul hw).aestronglyMeasurable B ?_
  refine (ae_restrict_iff' measurableSet_uIoc).2 (Eventually.of_forall fun q hq => ?_)
  rw [norm_mul]
  refine (mul_le_of_le_one_right (norm_nonneg _) (hw1 q)).trans (hB _ ?_)
  have h1 := hΘ hq.1.le
  have h2 := hΘ hq.2
  constructor <;> linarith

lemma e_meas {Θ : ℝ → ℝ} (hΘ : Monotone Θ) : Measurable fun q => e (Θ q) :=
  e_cont.measurable.comp hΘ.measurable

lemma Ker.datum {E} (h : Ker E) {Θ : ℝ → ℝ} (hΘ : Monotone Θ)
    (hcl : ∫ q in (0:ℝ)..1, e (Θ q) = 0) : Datum (avS Θ E) (avP Θ E) := by
  have hSd : ∀ φ, HasDerivAt (avS Θ E) (∫ q in (0:ℝ)..1, deriv E (φ - Θ q) * 1) φ := fun φ =>
    avg_deriv (fun x => (h.Es.differentiable (by simp) x).hasDerivAt)
      (h.Es.continuous_deriv (by simp)) hΘ measurable_const (by simp) φ
  refine ⟨avg_smooth hΘ measurable_const (by simp) h.Es,
    avg_smooth hΘ (e_meas hΘ) (fun q => (norm_e _).le) h.Qs, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [(hSd x).deriv]
    apply intervalIntegral.intervalIntegral_pos_of_pos _ (fun q => by simpa using h.Ed _) one_pos
    exact avg_ii hΘ (w := fun _ => (1:ℝ)) measurable_const (by simp)
      (h.Es.continuous_deriv (by simp)) x 0 1
  · intro x
    have h1 : ∀ q, E (x + 2 * Real.pi - Θ q) * 1 = E (x - Θ q) * 1 + 1 := by
      intro q
      rw [show x + 2 * Real.pi - Θ q = x - Θ q + 2 * Real.pi by ring, h.Ep]; ring
    simp only [avS, h1]
    rw [intervalIntegral.integral_add (avg_ii hΘ (w := fun _ => (1:ℝ)) measurable_const (by simp)
      h.Es.continuous x 0 1) intervalIntegrable_const]
    simp
  · intro x
    refine (avg_deriv h.Qd h.contd.continuous hΘ (e_meas hΘ)
      (fun q => (norm_e _).le) x).congr_deriv ?_
    rw [(hSd x).deriv, ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_mul_const]
    congr 1
    funext q
    have : e x = e (x - Θ q) * e (Θ q) := by rw [← e_add]; congr 1; ring
    rw [this]; push_cast; ring
  · intro x
    have h1 : ∀ q, Q E (x + 2 * Real.pi - Θ q) * e (Θ q)
        = Q E (x - Θ q) * e (Θ q) + Q E (2 * Real.pi) * e (Θ q) := by
      intro q
      rw [show x + 2 * Real.pi - Θ q = x - Θ q + 2 * Real.pi by ring, h.Qp]; ring
    simp only [avP, h1]
    rw [intervalIntegral.integral_add (avg_ii hΘ (e_meas hΘ) (fun q => (norm_e _).le)
      h.Qs.continuous x 0 1), intervalIntegral.integral_const_mul, hcl]
    · simp
    · exact avg_ii hΘ (e_meas hΘ) (fun q => (norm_e _).le)
        (F := fun _ => Q E (2 * Real.pi)) continuous_const x 0 1

/-- The key estimate: the distance of two averaged tables is at most the `L¹`-distance of the
kernels, whatever the curve. -/
lemma dB_ker_le {E₀ E₁} (h₀ : Ker E₀) (h₁ : Ker E₁) {Θ : ℝ → ℝ} (hΘ : Monotone Θ)
    (hcl : ∫ q in (0:ℝ)..1, e (Θ q) = 0) (c : ℂ) :
    dB (table (avS Θ E₀) (avP Θ E₀) c) (table (avS Θ E₁) (avP Θ E₁) c)
      ≤ ENNReal.ofReal (∫ x in (0:ℝ)..(2 * Real.pi), |E₁ x - E₀ x|) := by
  apply dB_le (h₀.datum hΘ hcl) (h₁.datum hΘ hcl)
  set M := ∫ x in (0:ℝ)..(2 * Real.pi), |E₁ x - E₀ x| with hM
  set D : ℝ → ℝ := fun x => E₁ x - E₀ x with hD
  have hDc : Continuous D := h₁.Es.continuous.sub h₀.Es.continuous
  have hDp : Function.Periodic (fun x => |D x|) (2 * Real.pi) := by
    intro x; simp only [hD, h₀.Ep, h₁.Ep]; congr 1; ring
  set R : ℝ → ℂ := fun x => (Q E₁ x - Q E₀ x) - ((D x : ℝ) : ℂ) * e x with hR
  have hRd : ∀ x, HasDerivAt R (-(((D x : ℝ) : ℂ) * (Complex.I * e x))) x := by
    intro x
    have d1 := (h₁.Es.differentiable (by simp) x).hasDerivAt
    have d0 := (h₀.Es.differentiable (by simp) x).hasDerivAt
    have := ((h₁.Qd x).sub (h₀.Qd x)).sub (((d1.sub d0).ofReal_comp).mul (e_hasDeriv x))
    refine this.congr_deriv ?_
    simp only [hD, Pi.sub_apply]
    push_cast; ring
  have hRc : Continuous R := continuous_iff_continuousAt.2 fun x => (hRd x).continuousAt
  have hdc : Continuous fun x => -(((D x : ℝ) : ℂ) * (Complex.I * e x)) :=
    ((Complex.continuous_ofReal.comp hDc).mul (continuous_const.mul e_cont)).neg
  have hRM : ∀ x y, x ≤ y → y ≤ x + 2 * Real.pi → ‖R y - R x‖ ≤ M := by
    intro x y hxy hyx
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hRd t)
      (hdc.intervalIntegrable _ _)]
    calc _ ≤ ∫ t in x..y, ‖-(((D t : ℝ) : ℂ) * (Complex.I * e t))‖ :=
          intervalIntegral.norm_integral_le_integral_norm hxy
      _ = ∫ t in x..y, |D t| := by
          congr 1; funext t; simp [norm_e]
      _ ≤ ∫ t in x..(x + 2 * Real.pi), |D t| :=
          intervalIntegral.integral_mono_interval le_rfl hxy hyx
            (Eventually.of_forall fun t => abs_nonneg _) (hDc.abs.intervalIntegrable _ _)
      _ = M := by rw [hDp.intervalIntegral_add_eq x 0, zero_add]
  have hrep : ∀ φ, (avP Θ E₁ φ - avP Θ E₀ φ) - ((avS Θ E₁ φ - avS Θ E₀ φ : ℝ) : ℂ) * e φ
      = ∫ q in (0:ℝ)..1, R (φ - Θ q) * e (Θ q) := by
    intro φ
    have i1 := avg_ii hΘ (e_meas hΘ) (fun q => (norm_e _).le) h₁.Qs.continuous φ 0 1
    have i0 := avg_ii hΘ (e_meas hΘ) (fun q => (norm_e _).le) h₀.Qs.continuous φ 0 1
    have j1 := avg_ii hΘ (w := fun _ => (1:ℝ)) measurable_const (by simp) h₁.Es.continuous φ 0 1
    have j0 := avg_ii hΘ (w := fun _ => (1:ℝ)) measurable_const (by simp) h₀.Es.continuous φ 0 1
    have k0 : IntervalIntegrable
        (fun q => ((E₁ (φ - Θ q) * 1 - E₀ (φ - Θ q) * 1 : ℝ) : ℂ)) volume 0 1 :=
      ⟨(j1.sub j0).1.ofReal, (j1.sub j0).2.ofReal⟩
    have k := k0.mul_const (e φ)
    unfold avP avS
    rw [← intervalIntegral.integral_sub i1 i0, ← intervalIntegral.integral_sub j1 j0,
      ← intervalIntegral.integral_ofReal, ← intervalIntegral.integral_mul_const,
      ← intervalIntegral.integral_sub (i1.sub i0) k]
    congr 1
    funext q
    have : e φ = e (φ - Θ q) * e (Θ q) := by rw [← e_add]; congr 1; ring
    simp only [hR, hD, this]; push_cast; ring
  intro x y hxy hyx
  rw [hrep, hrep, ← intervalIntegral.integral_sub
    (avg_ii hΘ (e_meas hΘ) (fun q => (norm_e _).le) hRc y 0 1)
    (avg_ii hΘ (e_meas hΘ) (fun q => (norm_e _).le) hRc x 0 1)]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1) (C := M)
    (f := fun q => R (y - Θ q) * e (Θ q) - R (x - Θ q) * e (Θ q)) (fun q _ => by
      rw [← sub_mul, norm_mul, norm_e, mul_one]
      exact hRM _ _ (by linarith) (by linarith))
  simpa using this

/-! ### The Poisson kernels -/

/-- The primitive of the Poisson kernel of the disc of radius `r`. -/
noncomputable def pk (r x : ℝ) : ℝ :=
  1 / 2 + x / (2 * Real.pi) +
    Real.arctan (r * Real.sin x / (1 - r * Real.cos x)) / Real.pi

lemma pk_den {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) (x : ℝ) : 0 < 1 - r * Real.cos x := by
  have := mul_le_of_le_one_right h0 (Real.cos_le_one x)
  linarith

lemma pk_ker {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) : Ker (pk r) := by
  have hden := pk_den h0 h1
  have hd : ∀ x, HasDerivAt (pk r) ((1 - r ^ 2) /
      (2 * Real.pi * ((1 - r * Real.cos x) ^ 2 + (r * Real.sin x) ^ 2))) x := by
    intro x
    have hne := (hden x).ne'
    have a1 := ((Real.hasDerivAt_sin x).const_mul r).div
      (((Real.hasDerivAt_cos x).const_mul r).const_sub 1) hne
    have a2 := ((((hasDerivAt_id x).div_const (2 * Real.pi)).const_add (1/2)).add
      (a1.arctan.div_const Real.pi))
    refine a2.congr_deriv ?_
    have hs : (1 - r * Real.cos x) ^ 2 + (r * Real.sin x) ^ 2 ≠ 0 := by
      have := pow_pos (hden x) 2
      positivity
    have hs2 : 1 + (r * Real.sin x / (1 - r * Real.cos x)) ^ 2 ≠ 0 := by positivity
    have hpi := Real.pi_ne_zero
    have hsq := Real.sin_sq_add_cos_sq x
    simp only [Pi.div_apply] at *
    have e1 : 1 / (1 + (r * Real.sin x / (1 - r * Real.cos x)) ^ 2)
        = (1 - r * Real.cos x) ^ 2 / ((1 - r * Real.cos x) ^ 2 + (r * Real.sin x) ^ 2) := by
      field_simp
    rw [e1]
    field_simp
    linear_combination (- r ^ 2) * hsq
  refine ⟨?_, ?_, ?_⟩
  · unfold pk
    exact (contDiff_const.add (contDiff_id.div_const _)).add
      ((Real.contDiff_arctan.comp ((contDiff_const.mul Real.contDiff_sin).div
        (contDiff_const.sub (contDiff_const.mul Real.contDiff_cos))
        fun x => (hden x).ne')).div_const _)
  · intro x
    rw [(hd x).deriv]
    have := pow_pos (hden x) 2
    have h2 : 0 < 1 - r ^ 2 := by nlinarith
    have := Real.pi_pos
    positivity
  · intro x
    have := Real.pi_ne_zero
    simp only [pk, Real.sin_add_two_pi, Real.cos_add_two_pi]
    field_simp
    ring

lemma pk_bound (r x : ℝ) : |pk r x - (1 / 2 + x / (2 * Real.pi))| ≤ 1 / 2 := by
  have h1 := Real.arctan_lt_pi_div_two (r * Real.sin x / (1 - r * Real.cos x))
  have h2 := Real.neg_pi_div_two_lt_arctan (r * Real.sin x / (1 - r * Real.cos x))
  have hp := Real.pi_pos
  simp only [pk, add_sub_cancel_left]
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, abs_le]
  constructor <;> linarith

lemma pk_one {x : ℝ} (h0 : 0 < x) (h1 : x < 2 * Real.pi) : pk 1 x = 1 := by
  have hs : 0 < Real.sin (x / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have ha : 1 * Real.sin x / (1 - 1 * Real.cos x) = Real.tan (Real.pi / 2 - x / 2) := by
    rw [Real.tan_pi_div_two_sub, Real.tan_eq_sin_div_cos, inv_div]
    have e1 : Real.sin x = 2 * Real.sin (x/2) * Real.cos (x/2) := by
      rw [← Real.sin_two_mul]; congr 1; ring
    have e2 : 1 - Real.cos x = 2 * Real.sin (x/2) ^ 2 := by
      have h2 := Real.cos_two_mul (x/2)
      rw [show 2 * (x / 2) = x by ring] at h2
      have := Real.sin_sq_add_cos_sq (x/2)
      linarith
    rw [one_mul, one_mul, e1, e2]
    field_simp
  rw [pk, ha, Real.arctan_tan (by linarith) (by linarith)]
  have := Real.pi_ne_zero
  field_simp
  ring

lemma pk_tendsto {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 1)) {x : ℝ} (h0 : 0 < x)
    (h1 : x < 2 * Real.pi) : Tendsto (fun n => pk (r n) x) atTop (𝓝 1) := by
  have hc : Real.cos x ≠ 1 := by
    intro h
    rcases (Real.cos_eq_one_iff_of_lt_of_lt (by linarith) h1).1 h with rfl
    exact lt_irrefl _ h0
  have : ContinuousAt (fun r => pk r x) 1 := by
    unfold pk
    have hne : 1 - 1 * Real.cos x ≠ 0 := by
      rw [one_mul]; exact sub_ne_zero.2 (Ne.symm hc)
    have h2 : ContinuousAt (fun r => r * Real.sin x / (1 - r * Real.cos x)) 1 :=
      ContinuousAt.div (continuousAt_id.mul continuousAt_const)
        (continuousAt_const.sub (continuousAt_id.mul continuousAt_const)) hne
    exact continuousAt_const.add ((Real.continuous_arctan.continuousAt.comp h2).div_const _)
  have h3 := this.tendsto.comp hr
  rwa [pk_one h0 h1] at h3

lemma pk_L1 {r : ℕ → ℝ} (h0 : ∀ n, 0 ≤ r n) (h1 : ∀ n, r n < 1) (hr : Tendsto r atTop (𝓝 1)) :
    Tendsto (fun n => ∫ x in (0:ℝ)..(2 * Real.pi), |pk (r n) x - 1|) atTop (𝓝 0) := by
  have hp := Real.pi_pos
  have : Tendsto (fun n => ∫ x in (0:ℝ)..(2 * Real.pi), |pk (r n) x - 1|) atTop
      (𝓝 (∫ x in (0:ℝ)..(2 * Real.pi), (0:ℝ))) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
    · exact Eventually.of_forall fun n =>
        (((pk_ker (h0 n) (h1 n)).Es.continuous.sub continuous_const).abs).aestronglyMeasurable
    · refine Eventually.of_forall fun n => Eventually.of_forall fun x hx => ?_
      rw [uIoc_of_le (by positivity)] at hx
      have h := abs_le.1 (pk_bound (r n) x)
      have h2 : 0 ≤ x / (2 * Real.pi) := div_nonneg hx.1.le (by positivity)
      have h3 : x / (2 * Real.pi) ≤ 1 := (div_le_one (by positivity)).2 hx.2
      rw [Real.norm_eq_abs, abs_abs, abs_le]
      constructor <;> linarith [h.1, h.2]
    · exact intervalIntegrable_const
    · have : ∀ᵐ x : ℝ, x ≠ 2 * Real.pi := by
        simp [ae_iff]
      filter_upwards [this] with x hx hx2
      rw [uIoc_of_le (by positivity)] at hx2
      have := ((pk_tendsto hr hx2.1 (lt_of_le_of_ne hx2.2 hx)).sub_const 1).abs
      simpa using this
  simpa using this
