import Mathlib

namespace Swarm

open MeasureTheory Set Metric Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

/-- Euclidean three-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-! ### A one-dimensional covering lemma -/

lemma vit {X : Type*} [MeasurableSpace X] (μ : Measure X) (Y : Set X) (g r : X → ℝ) (T : Set ℝ)
    (R L C : ℝ) (hC : 0 ≤ C)
    (hr : ∀ y ∈ Y, 0 < r y ∧ r y ≤ R) (hT : ∀ y ∈ Y, closedBall (g y) (r y) ⊆ T)
    (hL : volume T ≤ ENNReal.ofReal L)
    (hμ : ∀ y ∈ Y, μ {z ∈ Y | |g z - g y| ≤ 5 * r y} ≤ ENNReal.ofReal (C * r y)) :
    μ Y ≤ ENNReal.ofReal (C * L) := by
  obtain ⟨u, huY, hdis, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
    Y g r R (fun a ha => (hr a ha).2) 5 (by norm_num)
  have hcount : u.Countable := by
    apply hdis.countable_of_nonempty_interior
    intro a ha
    rw [interior_closedBall _ (hr a (huY ha)).1.ne']
    exact ⟨g a, mem_ball_self (hr a (huY ha)).1⟩
  have hsub : Y ⊆ ⋃ y ∈ u, {z ∈ Y | |g z - g y| ≤ 5 * r y} := by
    intro z hz
    obtain ⟨b, hb, hzb⟩ := hcov z hz
    simp only [mem_iUnion]
    refine ⟨b, hb, hz, ?_⟩
    have := hzb (mem_closedBall_self (hr z hz).1.le)
    simpa [Real.dist_eq] using this
  have hsum : ∑' y : u, ENNReal.ofReal (r y) ≤ ENNReal.ofReal L := by
    calc ∑' y : u, ENNReal.ofReal (r y) ≤ ∑' y : u, volume (closedBall (g y) (r y)) := by
          refine tsum_le_tsum (fun y => ?_)
          rw [Real.volume_closedBall]
          exact ENNReal.ofReal_le_ofReal (by linarith [(hr y (huY y.2)).1])
      _ = volume (⋃ y ∈ u, closedBall (g y) (r y)) :=
          (measure_biUnion hcount hdis (fun _ _ => measurableSet_closedBall)).symm
      _ ≤ volume T := measure_mono (iUnion₂_subset fun y hy => hT y (huY hy))
      _ ≤ _ := hL
  calc μ Y ≤ μ (⋃ y ∈ u, {z ∈ Y | |g z - g y| ≤ 5 * r y}) := measure_mono hsub
    _ ≤ ∑' y : u, μ {z ∈ Y | |g z - g y| ≤ 5 * r y} := measure_biUnion_le _ hcount _
    _ ≤ ∑' y : u, ENNReal.ofReal C * ENNReal.ofReal (r y) := by
          refine tsum_le_tsum (fun y => ?_)
          rw [← ENNReal.ofReal_mul hC]
          exact hμ y (huY y.2)
    _ = ENNReal.ofReal C * ∑' y : u, ENNReal.ofReal (r y) := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal C * ENNReal.ofReal L := by gcongr
    _ = _ := (ENNReal.ofReal_mul hC).symm

/-! ### The functionals -/

/-- unnormalised projection -/
noncomputable def R (θ : ℝ) (w : E3) : ℝ :=
  w 0 * Real.cos (2 * Real.pi * θ) + w 1 * Real.sin (2 * Real.pi * θ) + w 2

/-- first boosted coordinate -/
noncomputable def Fa (θ s : ℝ) (w : E3) : ℝ := R θ w / s ^ 2
/-- second boosted coordinate -/
noncomputable def Fb (θ s : ℝ) (w : E3) : ℝ :=
  (- w 0 * Real.sin (2 * Real.pi * θ) + w 1 * Real.cos (2 * Real.pi * θ)) / s
/-- third boosted coordinate -/
noncomputable def Fk (θ : ℝ) (w : E3) : ℝ :=
  w 2 - w 0 * Real.cos (2 * Real.pi * θ) - w 1 * Real.sin (2 * Real.pi * θ)
/-- boosted max-norm -/
noncomputable def N (θ s : ℝ) (w : E3) : ℝ := max |Fa θ s w| (max |Fb θ s w| |Fk θ w|)
/-- the height functional -/
noncomputable def H (θ s : ℝ) (w : E3) : ℝ := Fa θ s w + Fk θ w

lemma quad_root (a b k n : ℝ) (hn : n = max |a| (max |b| |k|)) (h : |a + k| ≤ n / 4) :
    ∃ v : ℝ, |v| ≤ 2 ∧ a + 2 * b * v + k * v ^ 2 = 0 := by
  have hcont : Continuous fun v : ℝ => a + 2 * b * v + k * v ^ 2 := by fun_prop
  have key : ∀ p q : ℝ, -2 ≤ p → p ≤ q → q ≤ 2 →
      (a + 2 * b * p + k * p ^ 2) * (a + 2 * b * q + k * q ^ 2) ≤ 0 →
      ∃ v : ℝ, |v| ≤ 2 ∧ a + 2 * b * v + k * v ^ 2 = 0 := by
    intro p q hp hpq hq hm
    rcases mul_nonpos_iff.1 hm with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · obtain ⟨v, hv, hv0⟩ := intermediate_value_Icc' hpq hcont.continuousOn ⟨h2, h1⟩
      exact ⟨v, abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩, hv0⟩
    · obtain ⟨v, hv, hv0⟩ := intermediate_value_Icc hpq hcont.continuousOn ⟨h1, h2⟩
      exact ⟨v, abs_le.2 ⟨by linarith [hv.1], by linarith [hv.2]⟩, hv0⟩
  have hn0 : 0 ≤ n := by rw [hn]; positivity
  have ha : |a| ≤ n := by rw [hn]; exact le_max_left _ _
  have hk : |k| ≤ n := by rw [hn]; exact (le_max_right _ _).trans (le_max_right _ _)
  by_cases hb : n / 4 ≤ |b|
  · apply key (-1) 1 (by norm_num) (by norm_num) (by norm_num)
    have h1 : (a + k) ^ 2 ≤ (n / 4) ^ 2 := sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
    have h2 : (n / 4) ^ 2 ≤ b ^ 2 := by rw [← sq_abs b]; gcongr
    nlinarith [sq_nonneg b]
  · push Not at hb
    apply key 0 2 (by norm_num) (by norm_num) (by norm_num)
    have ha3 : 3 * n / 4 ≤ |a| := by
      rcases max_choice |a| (max |b| |k|) with h1 | h1
      · rw [h1] at hn; linarith
      rcases max_choice |b| |k| with h2 | h2
      · rw [h1, h2] at hn; linarith [abs_nonneg b]
      · rw [h1, h2] at hn
        have : |k| ≤ |a + k| + |a| := by
          calc |k| = |(a + k) - a| := by ring_nf
            _ ≤ _ := abs_sub _ _
        linarith
    have h3 : |a * (4 * (a + k) + 4 * b)| ≤ |a| * (2 * n) := by
      rw [abs_mul]; gcongr
      calc |4 * (a + k) + 4 * b| ≤ |4 * (a + k)| + |4 * b| := abs_add_le _ _
        _ = 4 * |a + k| + 4 * |b| := by simp [abs_mul]
        _ ≤ _ := by linarith
    have h4 := (abs_le.1 h3).2
    have h5 : a ^ 2 = |a| * |a| := by rw [← sq, sq_abs]
    nlinarith [abs_nonneg a]

lemma R_eq (θ s : ℝ) (hs : 0 < s) (w : E3) (τ : ℝ) :
    R (θ + τ) w = (s ^ 2 * Fa θ s w - Fk θ w) / 2 * Real.cos (2 * Real.pi * τ)
      + s * Fb θ s w * Real.sin (2 * Real.pi * τ) + (s ^ 2 * Fa θ s w + Fk θ w) / 2 := by
  have h1 : s ^ 2 * Fa θ s w = R θ w := by unfold Fa; field_simp
  have h2 : s * Fb θ s w =
    (- w 0 * Real.sin (2 * Real.pi * θ) + w 1 * Real.cos (2 * Real.pi * θ)) := by
    unfold Fb; field_simp
  rw [h1, h2]
  unfold R Fk
  rw [mul_add, Real.cos_add, Real.sin_add]
  ring

lemma R_root (θ s : ℝ) (hs : 0 < s) (w : E3) (h : |H θ s w| ≤ N θ s w / 4) :
    ∃ t : ℝ, |t - θ| ≤ s ∧ R t w = 0 := by
  obtain ⟨v, hv, hv0⟩ := quad_root (Fa θ s w) (Fb θ s w) (Fk θ w) _ rfl h
  set u := s * v with hu
  have hpi := Real.pi_pos
  refine ⟨θ + Real.arctan u / Real.pi, ?_, ?_⟩
  · have h1 : |Real.arctan u| ≤ |u| := Real.abs_arctan_le_abs
    have h2 : |u| ≤ s * 2 := by
      rw [hu, abs_mul, abs_of_pos hs]; gcongr
    rw [add_sub_cancel_left, abs_div, abs_of_pos hpi, div_le_iff₀ hpi]
    nlinarith [Real.pi_gt_three]
  · rw [R_eq θ s hs]
    have e : 2 * Real.pi * (Real.arctan u / Real.pi) = 2 * Real.arctan u := by field_simp
    have hc := Real.cos_sq_arctan u
    have hp : (0:ℝ) < 1 + u ^ 2 := by positivity
    have hsn : Real.sin (Real.arctan u) = u * Real.cos (Real.arctan u) := by
      have := Real.tan_arctan u
      rw [Real.tan_eq_sin_div_cos, div_eq_iff (Real.cos_arctan_pos u).ne'] at this
      exact this
    rw [e, Real.cos_two_mul, Real.sin_two_mul, hsn]
    have hc' : Real.cos (Real.arctan u) ^ 2 * (1 + u ^ 2) = 1 := by rw [hc]; field_simp
    set c := Real.cos (Real.arctan u)
    have hu2 : u ^ 2 = s ^ 2 * v ^ 2 := by rw [hu]; ring
    have : (s ^ 2 * Fa θ s w - Fk θ w) / 2 * (2 * c ^ 2 - 1) + s * Fb θ s w * (2 * (u * c) * c) +
        (s ^ 2 * Fa θ s w + Fk θ w) / 2
        = c ^ 2 * s ^ 2 * (Fa θ s w + 2 * Fb θ s w * v + Fk θ w * v ^ 2)
          + Fk θ w * (1 - c ^ 2 * (1 + u ^ 2)) := by
      rw [hu]; ring
    rw [this, hv0, hc']; ring

lemma R_lip (θ s h : ℝ) (hs : 0 < s) (hs1 : s ≤ 1) (w : E3) (hw : N θ s w ≤ h) (t t' : ℝ)
    (ht : |t - θ| ≤ 2 * s) (ht' : |t' - θ| ≤ 2 * s) :
    |R t w - R t' w| ≤ 100 * s * h * |t - t'| := by
  have h0 : 0 ≤ h := le_trans (by unfold N; positivity) hw
  have ha : |Fa θ s w| ≤ h := (le_max_left _ _).trans hw
  have hb : |Fb θ s w| ≤ h := ((le_max_left _ _).trans (le_max_right _ _)).trans hw
  have hk : |Fk θ w| ≤ h := ((le_max_right _ _).trans (le_max_right _ _)).trans hw
  have e1 : R t w = R (θ + (t - θ)) w := by ring_nf
  have e2 : R t' w = R (θ + (t' - θ)) w := by ring_nf
  rw [e1, e2, R_eq θ s hs, R_eq θ s hs]
  set x := t - θ
  set y := t' - θ
  have exy : t - t' = x - y := by simp [x, y]
  rw [exy]
  have hpi := Real.pi_pos
  have hpi2 := Real.pi_lt_d2
  have hs2 : s ^ 2 ≤ 1 := by nlinarith
  have hA : |(s ^ 2 * Fa θ s w - Fk θ w) / 2| ≤ h := by
    have : |s ^ 2 * Fa θ s w| ≤ h := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < s ^ 2)]
      nlinarith [abs_nonneg (Fa θ s w)]
    rw [abs_le] at *
    constructor <;> linarith [this.1, this.2, hk.1, hk.2]
  have hB : |s * Fb θ s w| ≤ s * h := by
    rw [abs_mul, abs_of_pos hs]; gcongr
  have hsin : |Real.sin (2 * Real.pi * x) - Real.sin (2 * Real.pi * y)|
      ≤ 2 * Real.pi * |x - y| := by
    have := Real.lipschitzWith_sin.dist_le_mul (2 * Real.pi * x) (2 * Real.pi * y)
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at this
    simpa using this
  have hcos : |Real.cos (2 * Real.pi * x) - Real.cos (2 * Real.pi * y)|
      ≤ (4 * Real.pi * s) * (2 * Real.pi * |x - y|) := by
    rw [Real.cos_sub_cos, abs_mul, abs_mul]
    have a1 : |Real.sin ((2 * Real.pi * x + 2 * Real.pi * y) / 2)| ≤ 4 * Real.pi * s := by
      refine Real.abs_sin_le_abs.trans ?_
      have : (2 * Real.pi * x + 2 * Real.pi * y) / 2 = Real.pi * (x + y) := by ring
      rw [this, abs_mul, abs_of_pos hpi]
      nlinarith [abs_add_le x y]
    have a2 : |Real.sin ((2 * Real.pi * x - 2 * Real.pi * y) / 2)| ≤ Real.pi * |x - y| := by
      refine Real.abs_sin_le_abs.trans ?_
      have : (2 * Real.pi * x - 2 * Real.pi * y) / 2 = Real.pi * (x - y) := by ring
      rw [this, abs_mul, abs_of_pos hpi]
    calc |(-2:ℝ)| * |Real.sin ((2 * Real.pi * x + 2 * Real.pi * y) / 2)| *
          |Real.sin ((2 * Real.pi * x - 2 * Real.pi * y) / 2)|
        ≤ 2 * (4 * Real.pi * s) * (Real.pi * |x - y|) := by
          rw [show |(-2:ℝ)| = 2 by norm_num]; gcongr
      _ = _ := by ring
  set A := (s ^ 2 * Fa θ s w - Fk θ w) / 2
  set B := s * Fb θ s w
  calc _ = |A * (Real.cos (2 * Real.pi * x) - Real.cos (2 * Real.pi * y))
        + B * (Real.sin (2 * Real.pi * x) - Real.sin (2 * Real.pi * y))| := by ring_nf
    _ ≤ |A| * |Real.cos (2 * Real.pi * x) - Real.cos (2 * Real.pi * y)|
        + |B| * |Real.sin (2 * Real.pi * x) - Real.sin (2 * Real.pi * y)| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
    _ ≤ h * ((4 * Real.pi * s) * (2 * Real.pi * |x - y|)) + (s * h) * (2 * Real.pi * |x - y|) := by
          gcongr
    _ = (8 * Real.pi ^ 2 + 2 * Real.pi) * (s * h * |x - y|) := by ring
    _ ≤ 100 * (s * h * |x - y|) := by
          gcongr
          nlinarith
    _ = _ := by ring
