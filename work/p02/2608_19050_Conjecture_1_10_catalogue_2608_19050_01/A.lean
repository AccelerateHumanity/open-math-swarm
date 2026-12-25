import Mathlib
namespace Swarm
open MeasureTheory Set Real

/-- positive part of `g - p/x - q/(1-x)` -/
noncomputable def ph (g p q x : ℝ) : ℝ := max (g - p / x - q / (1 - x)) 0
/-- its integral over the unit interval -/
noncomputable def F (g p q : ℝ) : ℝ := ∫ x in (0:ℝ)..1, ph g p q x
/-- the Bellman kernel -/
noncomputable def G (p q : ℝ) : ℝ := sInf {g | 0 ≤ g ∧ 1 ≤ F g p q}

lemma ph_nonneg (g p q x : ℝ) : 0 ≤ ph g p q x := le_max_right _ _

lemma ph_meas (g p q : ℝ) : Measurable (ph g p q) := by unfold ph; fun_prop

lemma ph_le {g p q x : ℝ} (hg : 0 ≤ g) (hp : 0 ≤ p) (hq : 0 ≤ q) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    ph g p q x ≤ g := by
  have := div_nonneg hp h0
  have := div_nonneg hq (sub_nonneg.2 h1)
  exact max_le (by linarith) hg

lemma ph_int {g p q a b : ℝ} (hg : 0 ≤ g) (hp : 0 ≤ p) (hq : 0 ≤ q) (h0 : 0 ≤ a) (hab : a ≤ b)
    (h1 : b ≤ 1) : IntervalIntegrable (ph g p q) volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
  refine Measure.integrableOn_of_bounded (M := g) (by simp) (ph_meas g p q).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  rw [Real.norm_of_nonneg (ph_nonneg _ _ _ _)]
  exact ph_le hg hp hq (h0.trans hx.1.le) (hx.2.trans h1)

lemma F_scale {g g' p q : ℝ} (hg : 0 ≤ g) (h : g ≤ g') (hp : 0 ≤ p) (hq : 0 ≤ q) :
    g' * F g p q ≤ g * F g' p q := by
  unfold F
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    ((ph_int hg hp hq le_rfl zero_le_one le_rfl).const_mul _)
    ((ph_int (hg.trans h) hp hq le_rfl zero_le_one le_rfl).const_mul _) ?_
  intro x hx
  have h1 := div_nonneg hp hx.1.le
  have h2 := div_nonneg hq (sub_nonneg.2 hx.2.le)
  unfold ph
  rw [mul_max_of_nonneg _ _ (hg.trans h), mul_max_of_nonneg _ _ hg]
  refine max_le_max ?_ (by simp)
  nlinarith [mul_le_mul_of_nonneg_right h h1, mul_le_mul_of_nonneg_right h h2]

lemma F_mono {g g' p q p' q' : ℝ} (hg : 0 ≤ g) (h : g ≤ g') (hp' : 0 ≤ p') (hq' : 0 ≤ q')
    (hp : p' ≤ p) (hq : q' ≤ q) : F g p q ≤ F g' p' q' := by
  unfold F
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (ph_int hg (hp'.trans hp) (hq'.trans hq) le_rfl zero_le_one le_rfl)
    (ph_int (hg.trans h) hp' hq' le_rfl zero_le_one le_rfl) ?_
  intro x hx
  have h1 := div_le_div_of_nonneg_right hp hx.1.le
  have h2 := div_le_div_of_nonneg_right hq (sub_nonneg.2 hx.2.le)
  unfold ph
  exact max_le_max (by linarith) le_rfl

lemma F_lip {g g' p q : ℝ} (hg : 0 ≤ g) (h : g ≤ g') (hp : 0 ≤ p) (hq : 0 ≤ q) :
    F g' p q ≤ F g p q + (g' - g) := by
  have h3 : (g' - g) = ∫ x in (0:ℝ)..1, (g' - g) := by simp
  unfold F
  rw [h3, ← intervalIntegral.integral_add (ph_int hg hp hq le_rfl zero_le_one le_rfl) (by simp)]
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (ph_int (hg.trans h) hp hq le_rfl zero_le_one le_rfl)
    ((ph_int hg hp hq le_rfl zero_le_one le_rfl).add (by simp)) ?_
  intro x hx
  unfold ph
  refine max_le ?_ ?_
  · have := le_max_left (g - p / x - q / (1 - x)) 0
    linarith
  · have := le_max_right (g - p / x - q / (1 - x)) 0
    linarith

lemma F_zero {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) : F 0 p q = 0 := by
  refine le_antisymm ?_ (intervalIntegral.integral_nonneg zero_le_one fun x _ => ph_nonneg _ _ _ _)
  have : (0:ℝ) = ∫ x in (0:ℝ)..1, (0:ℝ) := by simp
  conv_rhs => rw [this]
  unfold F
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (ph_int le_rfl hp hq le_rfl zero_le_one le_rfl) (by simp) ?_
  intro x hx
  exact ph_le le_rfl hp hq hx.1.le hx.2.le

lemma F_ge {g p q a b : ℝ} (hg : 0 ≤ g) (hp : 0 ≤ p) (hq : 0 ≤ q) (h0 : 0 ≤ a) (hab : a ≤ b)
    (h1 : b ≤ 1) : ∫ x in a..b, ph g p q x ≤ F g p q := by
  unfold F
  refine intervalIntegral.integral_mono_interval h0 hab h1 ?_
    (ph_int hg hp hq le_rfl zero_le_one le_rfl)
  exact Filter.Eventually.of_forall fun x => ph_nonneg _ _ _ _

lemma F_big {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) : 1 ≤ F (4 * p + 4 * q + 2) p q := by
  have hg : 0 ≤ 4 * p + 4 * q + 2 := by positivity
  refine le_trans ?_ (F_ge (a := 1/4) (b := 3/4) hg hp hq (by norm_num) (by norm_num) (by norm_num))
  have : (1:ℝ) = ∫ x in (1/4:ℝ)..(3/4), (2:ℝ) := by simp; norm_num
  conv_lhs => rw [this]
  refine intervalIntegral.integral_mono_on (by norm_num) (by simp)
    (ph_int hg hp hq (by norm_num) (by norm_num) (by norm_num)) ?_
  intro x hx
  have h1 : p / x ≤ 4 * p := by
    rw [div_le_iff₀ (by linarith [hx.1])]; nlinarith [hx.1]
  have h2 : q / (1 - x) ≤ 4 * q := by
    rw [div_le_iff₀ (by linarith [hx.2])]; nlinarith [hx.2]
  exact le_max_of_le_left (by linarith)

lemma G_ex {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) : 0 < G p q ∧ F (G p q) p q = 1 := by
  have hB : 0 ≤ 4 * p + 4 * q + 2 := by positivity
  have hc : ContinuousOn (fun g => F g p q) (Icc 0 (4 * p + 4 * q + 2)) := by
    have : LipschitzOnWith 1 (fun g => F g p q) (Icc 0 (4 * p + 4 * q + 2)) := by
      refine LipschitzOnWith.of_le_add_mul 1 ?_
      intro x hx y hy
      rcases le_total x y with h | h
      · have := F_mono hx.1 h hp hq le_rfl le_rfl
        have := dist_nonneg (x := x) (y := y)
        simp only [NNReal.coe_one, one_mul]; linarith
      · have := F_lip hy.1 h hp hq
        rw [Real.dist_eq, abs_of_nonneg (by linarith)]
        simp only [NNReal.coe_one, one_mul]; linarith
    exact this.continuousOn
  obtain ⟨g, hg, h1⟩ := intermediate_value_Icc hB hc
    (show (1:ℝ) ∈ Icc _ _ from ⟨by simp [F_zero hp hq], F_big hp hq⟩)
  simp only at h1
  have hpos : 0 < g := by
    rcases hg.1.eq_or_lt with h | h
    · rw [← h, F_zero hp hq] at h1; norm_num at h1
    · exact h
  have : G p q = g := by
    refine IsLeast.csInf_eq ⟨⟨hg.1, h1.ge⟩, ?_⟩
    rintro x ⟨hx, hx1⟩
    by_contra hlt
    push Not at hlt
    have := F_scale hx hlt.le hp hq
    rw [h1] at this
    nlinarith
  rw [this]; exact ⟨hpos, h1⟩

lemma G_le {g p q : ℝ} (hg : 0 ≤ g) (h : 1 ≤ F g p q) : G p q ≤ g :=
  csInf_le ⟨0, fun _ hx => hx.1⟩ ⟨hg, h⟩

lemma le_G {g p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : F g p q ≤ 1) : g ≤ G p q := by
  obtain ⟨h0, h1⟩ := G_ex hp hq
  by_contra hlt
  push Not at hlt
  have := F_scale h0.le hlt.le hp hq
  rw [h1] at this
  nlinarith

lemma G_mono {p q p' q' : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p ≤ p') (h' : q ≤ q') :
    G p q ≤ G p' q' := by
  obtain ⟨h0, h1⟩ := G_ex (hp.trans h) (hq.trans h')
  exact G_le h0.le (h1.ge.trans (F_mono h0.le le_rfl hp hq h h'))

lemma F_symm (g p q : ℝ) : F g p q = F g q p := by
  unfold F
  have := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) (fun x => ph g p q x) 1
  simp only [sub_self, sub_zero] at this
  rw [← this]
  congr 1; ext x
  unfold ph
  rw [sub_sub_cancel]; congr 1; ring

lemma G_symm (p q : ℝ) : G p q = G q p := by unfold G; simp_rw [F_symm _ p q]

/-- square root scale -/
noncomputable def P (s t : ℝ) : ℝ := √(G (s^2) (t^2))

lemma P_pos (s t : ℝ) : 0 < P s t := Real.sqrt_pos.2 (G_ex (sq_nonneg s) (sq_nonneg t)).1
lemma P_sq (s t : ℝ) : P s t ^ 2 = G (s^2) (t^2) :=
  Real.sq_sqrt (G_ex (sq_nonneg s) (sq_nonneg t)).1.le
lemma P_symm (s t : ℝ) : P s t = P t s := by unfold P; rw [G_symm]
lemma P_mono {s t s' t' : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (h : s ≤ s') (h' : t ≤ t') : P s t ≤ P s' t' :=
  Real.sqrt_le_sqrt (G_mono (sq_nonneg _) (sq_nonneg _) (by gcongr) (by gcongr))
lemma P_le {s t m : ℝ} (hm : 0 ≤ m) (h : 1 ≤ F (m^2) (s^2) (t^2)) : P s t ≤ m :=
  Real.sqrt_le_iff.2 ⟨hm, G_le (sq_nonneg m) h⟩
lemma le_P {s t m : ℝ} (h : F (m^2) (s^2) (t^2) ≤ 1) : m ≤ P s t :=
  Real.le_sqrt_of_sq_le (le_G (sq_nonneg _) (sq_nonneg _) h)

/-- `t ↦ P s t - t` is nonincreasing. -/
lemma P_contr {s t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) : P s (t + r) ≤ P s t + r := by
  have hm := P_pos s t
  set m := P s t with hmdef
  have hF : F (m^2) (s^2) (t^2) = 1 := by
    rw [hmdef, P_sq]; exact (G_ex (sq_nonneg s) (sq_nonneg t)).2
  have hm' : 0 < m + r := by linarith
  refine P_le hm'.le ?_
  set l := m / (m + r) with hl
  have hl0 : 0 < l := div_pos hm hm'
  have hl1 : l ≤ 1 := (div_le_one hm').2 (by linarith)
  have hlm : l * (m + r) = m := div_mul_cancel₀ _ hm'.ne'
  refine le_trans ?_ (F_ge (a := 0) (b := l) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) le_rfl hl0.le hl1)
  have hc := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1)
    (f := ph ((m + r)^2) (s^2) ((t + r)^2)) l
  rw [mul_zero, mul_one] at hc
  rw [← hc, ← intervalIntegral.integral_const_mul]
  refine hF.ge.trans ?_
  have hint : IntervalIntegrable (fun x => l * ph ((m + r)^2) (s^2) ((t + r)^2) (l * x)) volume 0 1 := by
    refine IntervalIntegrable.const_mul ?_ _
    have := (ph_int (g := (m+r)^2) (p := s^2) (q := (t+r)^2) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _)
      le_rfl hl0.le hl1).comp_mul_left (c := l)
    simpa [hl0.ne'] using this
  unfold F
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (ph_int (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) le_rfl zero_le_one le_rfl) hint ?_
  intro x hx
  unfold ph
  rw [mul_max_of_nonneg _ _ hl0.le, mul_zero]
  refine max_le_max ?_ le_rfl
  have hx0 := hx.1
  have h1x : 0 < 1 - x := by linarith [hx.2]
  have hz : 0 < m * (1 - x) := mul_pos hm h1x
  have hlx : 0 < 1 - l * x := by nlinarith
  have e1 : l * (s^2 / (l * x)) = s^2 / x := by field_simp
  have e2 : l * ((t + r)^2 / (1 - l * x)) = m * ((t + r)^2 / (m * (1 - x) + r)) := by
    have : (1 - l * x) * (m + r) = m * (1 - x) + r := by linear_combination -x * hlm
    rw [← this, hl]; field_simp
  have e3 : l * (m + r)^2 = m * (m + r) := by rw [pow_two, ← mul_assoc, hlm]
  have titu : (t + r)^2 / (m * (1 - x) + r) ≤ t^2 / (m * (1 - x)) + r := by
    rw [div_add' _ _ _ hz.ne', div_le_div_iff₀ (by linarith) hz]
    nlinarith [mul_nonneg hr (sq_nonneg (t - m * (1 - x)))]
  have e4 : m * (t^2 / (m * (1 - x))) = t^2 / (1 - x) := by field_simp
  have := mul_le_mul_of_nonneg_left titu hm.le
  rw [mul_add, e4] at this
  rw [mul_sub, mul_sub, e1, e2, e3]
  nlinarith

/-- integral bound from a pointwise bound by a function supported on `(a,b]` -/
lemma int_le_supp {f h : ℝ → ℝ} {M a b : ℝ} (hM : 0 ≤ M) (hab : a ≤ b)
    (hf : IntervalIntegrable f volume 0 M)
    (hh : IntervalIntegrable h volume a b) (h0 : ∀ x ∈ Ioc a b, 0 ≤ h x)
    (h1 : ∀ x ∈ Ioo 0 M, x ∈ Ioc a b → f x ≤ h x) (h2 : ∀ x ∈ Ioo 0 M, x ∉ Ioc a b → f x ≤ 0) :
    ∫ x in (0:ℝ)..M, f x ≤ ∫ x in a..b, h x := by
  have hhi : Integrable ((Ioc a b).indicator h) := by
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1 hh
  have hn : 0 ≤ (Ioc a b).indicator h := fun x => indicator_nonneg h0 x
  calc ∫ x in (0:ℝ)..M, f x ≤ ∫ x in (0:ℝ)..M, (Ioc a b).indicator h x := by
        refine intervalIntegral.integral_mono_on_of_le_Ioo hM hf hhi.intervalIntegrable ?_
        intro x hx
        by_cases hm : x ∈ Ioc a b
        · rw [indicator_of_mem hm]; exact h1 x hx hm
        · rw [indicator_of_notMem hm]; exact h2 x hx hm
    _ ≤ ∫ x, (Ioc a b).indicator h x := by
        rw [intervalIntegral.integral_of_le hM]
        exact setIntegral_le_integral hhi (Filter.Eventually.of_forall hn)
    _ = ∫ x in a..b, h x := by
        rw [integral_indicator measurableSet_Ioc, intervalIntegral.integral_of_le hab]

lemma int_formula {g p q a b : ℝ} (ha : 0 < a ∨ (a = 0 ∧ p = 0)) (hab : a ≤ b) (hb : b < 1) :
    IntervalIntegrable (fun x => g - p / x - q / (1 - x)) volume a b ∧
    ∫ x in a..b, (g - p / x - q / (1 - x)) =
      g * (b - a) - p * log (b / a) - q * log ((1 - a) / (1 - b)) := by
  have ha0 : 0 ≤ a := by rcases ha with h | h; exacts [h.le, h.1.ge]
  have hi1 : IntervalIntegrable (fun x => p / x) volume a b := by
    rcases ha with h | h
    · refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le hab]
      exact continuousOn_const.div continuousOn_id fun x hx => (h.trans_le hx.1).ne'
    · simp [h.2]
  have hi2 : IntervalIntegrable (fun x => q / (1 - x)) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hab]
    exact continuousOn_const.div (continuousOn_const.sub continuousOn_id) fun x hx =>
      (show (0:ℝ) < 1 - x by linarith [hx.2]).ne'
  refine ⟨(intervalIntegrable_const.sub hi1).sub hi2, ?_⟩
  rw [intervalIntegral.integral_sub (intervalIntegrable_const.sub hi1) hi2,
    intervalIntegral.integral_sub intervalIntegrable_const hi1]
  have j1 : ∫ x in a..b, p / x = p * log (b / a) := by
    rcases ha with h | h
    · simp_rw [div_eq_mul_inv p]
      rw [intervalIntegral.integral_const_mul, integral_inv_of_pos h (h.trans_le hab)]
    · simp [h.2]
  have j2 : ∫ x in a..b, q / (1 - x) = q * log ((1 - a) / (1 - b)) := by
    rw [intervalIntegral.integral_comp_sub_left (fun x => q / x) 1]
    simp_rw [div_eq_mul_inv q]
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos (by linarith) (by linarith)]
  rw [j1, j2]; simp; ring

/-- upper certificate -/
lemma P_le_cert {s t m a b : ℝ} (hm : 0 ≤ m) (ha : 0 < a ∨ (a = 0 ∧ s = 0)) (hab : a ≤ b) (hb : b < 1)
    (h : 1 ≤ m^2 * (b - a) - s^2 * log (b / a) - t^2 * log ((1 - a) / (1 - b))) : P s t ≤ m := by
  have ha0 : 0 ≤ a := by rcases ha with h | h; exacts [h.le, h.1.ge]
  obtain ⟨i1, i2⟩ := int_formula (g := m^2) (p := s^2) (q := t^2)
    (ha.imp_right fun h => ⟨h.1, by simp [h.2]⟩) hab hb
  refine P_le hm (h.trans ?_)
  rw [← i2]
  refine le_trans ?_ (F_ge (a := a) (b := b) (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) ha0 hab hb.le)
  exact intervalIntegral.integral_mono_on hab i1
    (ph_int (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) ha0 hab hb.le) fun x _ => le_max_left _ _

/-- lower certificate -/
lemma le_P_cert {s t m a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < 1)
    (h1 : m^2 * (a * b) ≤ s^2) (h2 : m^2 * ((1 - a) * (1 - b)) ≤ t^2)
    (h : m^2 * ((b - a) - a * b * log (b / a) - (1 - a) * (1 - b) * log ((1 - a) / (1 - b))) ≤ 1) :
    m ≤ P s t := by
  have ha' : 0 < a ∨ (a = 0 ∧ m^2 * (a * b) = 0) := by
    rcases ha.eq_or_lt with h | h
    · right; simp [← h]
    · exact Or.inl h
  obtain ⟨i1, i2⟩ := int_formula (g := m^2) (p := m^2 * (a * b)) (q := m^2 * ((1 - a) * (1 - b))) ha' hab hb
  refine le_P (le_trans ?_ h)
  rw [show m^2 * ((b - a) - a * b * log (b / a) - (1 - a) * (1 - b) * log ((1 - a) / (1 - b)))
    = m^2 * (b - a) - m^2 * (a * b) * log (b / a) - m^2 * ((1 - a) * (1 - b)) * log ((1 - a) / (1 - b))
    by ring, ← i2]
  have key : ∀ x, 0 < x → x < 1 → m^2 - m^2 * (a * b) / x - m^2 * ((1 - a) * (1 - b)) / (1 - x)
      = m^2 * ((x - a) * (b - x)) / (x * (1 - x)) := by
    intro x h0 h1
    have : 1 - x ≠ 0 := by linarith
    field_simp; ring
  have hle : ∀ x, 0 < x → x < 1 → m^2 - s^2 / x - t^2 / (1 - x)
      ≤ m^2 * ((x - a) * (b - x)) / (x * (1 - x)) := by
    intro x h0 h3
    rw [← key x h0 h3]
    have := div_le_div_of_nonneg_right h1 h0.le
    have := div_le_div_of_nonneg_right h2 (sub_pos.2 h3).le
    linarith
  have hnn : ∀ x ∈ Ioc a b, 0 ≤ m^2 - m^2 * (a * b) / x - m^2 * ((1 - a) * (1 - b)) / (1 - x) := by
    intro x hx
    have h0 : 0 < x := ha.trans_lt hx.1
    have h3 : x < 1 := hx.2.trans_lt hb
    rw [key x h0 h3]
    have := mul_nonneg (sub_nonneg.2 hx.1.le) (sub_nonneg.2 hx.2)
    have := sub_pos.2 h3
    positivity
  refine int_le_supp zero_le_one hab
    (ph_int (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) le_rfl zero_le_one le_rfl) i1 hnn ?_ ?_
  · intro x hx hm
    refine max_le ?_ (hnn x hm)
    rw [key x hx.1 hx.2]; exact hle x hx.1 hx.2
  · intro x hx hm
    refine max_le ((hle x hx.1 hx.2).trans ?_) le_rfl
    have : (x - a) * (b - x) ≤ 0 := by
      simp only [mem_Ioc, not_and_or, not_lt, not_le] at hm
      rcases hm with h | h
      · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    refine div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) this) ?_
    have := hx.1; have := sub_pos.2 hx.2; positivity

/-- uniform lower bound `P s t ≥ t + δ`, `δ = (c+e)/2` -/
lemma P_ge_shift {s t c e : ℝ} (ht : 0 ≤ t) (hc : 0 ≤ c) (hce : c < e) (h1 : c * e ≤ s^2)
    (h : (e^2 - c^2) / 2 - c * e * log (e / c) ≤ 1) : t + (c + e) / 2 ≤ P s t := by
  have he : 0 < e := hc.trans_lt hce
  set m := t + (c + e) / 2 with hmd
  have hm : 0 < m := by positivity
  refine le_P ?_
  let ψ : ℝ → ℝ := fun y => max ((c + e) - c * e / y - y) 0
  have hψm : Measurable ψ := by fun_prop
  have hψi : IntervalIntegrable ψ volume 0 m := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hm.le]
    refine Measure.integrableOn_of_bounded (M := c + e) (by simp) hψm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    have := div_nonneg (mul_nonneg hc he.le) hx.1.le
    exact max_le (by linarith [hx.1]) (by linarith)
  have hψi2 : IntervalIntegrable (fun x => m * ψ (m * x)) volume 0 1 := by
    refine IntervalIntegrable.const_mul ?_ _
    have := hψi.comp_mul_left (c := m)
    simpa [hm.ne'] using this
  have step1 : F (m^2) (s^2) (t^2) ≤ ∫ y in (0:ℝ)..m, ψ y := by
    have hcv := intervalIntegral.mul_integral_comp_mul_left (a := 0) (b := 1) (f := ψ) m
    rw [mul_zero, mul_one] at hcv
    rw [← hcv, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
      (ph_int (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) le_rfl zero_le_one le_rfl) hψi2 ?_
    intro x hx
    have h1x : 0 < 1 - x := by linarith [hx.2]
    simp only [ph, ψ]
    rw [mul_max_of_nonneg _ _ hm.le, mul_zero]
    refine max_le_max ?_ le_rfl
    have a1 : 2 * t * m - m^2 * (1 - x) ≤ t^2 / (1 - x) := by
      rw [le_div_iff₀ h1x]; nlinarith [sq_nonneg (t - m * (1 - x))]
    have a2 : m * (c * e / (m * x)) ≤ s^2 / x := by
      rw [show m * (c * e / (m * x)) = c * e / x by field_simp]
      exact div_le_div_of_nonneg_right h1 hx.1.le
    have a3 : m^2 = m * t + m * ((c + e) / 2) := by rw [pow_two]; nth_rw 2 [hmd]; ring
    nlinarith
  refine step1.trans ?_
  have key : ∀ y, 0 < y → (c + e) - c * e / y - y = (y - c) * (e - y) / y := by
    intro y hy; field_simp; ring
  have ii : IntervalIntegrable (fun y => (c + e) - c * e / y - y) volume c e ∧
      ∫ y in c..e, ((c + e) - c * e / y - y) = (e^2 - c^2) / 2 - c * e * log (e / c) := by
    have hi1 : IntervalIntegrable (fun x => c * e / x) volume c e := by
      rcases hc.eq_or_lt with h | h
      · simp [← h]
      · refine ContinuousOn.intervalIntegrable ?_
        rw [uIcc_of_le hce.le]
        exact continuousOn_const.div continuousOn_id fun x hx => (h.trans_le hx.1).ne'
    have hid : IntervalIntegrable (fun x : ℝ => x) volume c e := continuous_id.intervalIntegrable _ _
    refine ⟨(intervalIntegrable_const.sub hi1).sub hid, ?_⟩
    rw [intervalIntegral.integral_sub (intervalIntegrable_const.sub hi1) hid,
      intervalIntegral.integral_sub intervalIntegrable_const hi1]
    have j1 : ∫ x in c..e, c * e / x = c * e * log (e / c) := by
      rcases hc.eq_or_lt with h | h
      · simp [← h]
      · simp_rw [div_eq_mul_inv (c * e)]
        rw [intervalIntegral.integral_const_mul, integral_inv_of_pos h he]
    rw [j1, integral_id]; simp; ring
  refine le_trans ?_ (ii.2.le.trans h)
  refine int_le_supp hm.le hce.le hψi ii.1 ?_ ?_ ?_
  · intro y hy
    rw [key y (hc.trans_lt hy.1)]
    exact div_nonneg (mul_nonneg (by linarith [hy.1]) (by linarith [hy.2])) (hc.trans hy.1.le)
  · intro y hy hm
    refine max_le le_rfl ?_
    rw [key y hy.1]
    exact div_nonneg (mul_nonneg (by linarith [hm.1]) (by linarith [hm.2])) hy.1.le
  · intro y hy hm
    refine max_le ?_ le_rfl
    rw [key y hy.1]
    refine div_nonpos_of_nonpos_of_nonneg ?_ hy.1.le
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at hm
    rcases hm with h | h
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    · exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)

lemma P_ge_add (s t : ℝ) : s + t ≤ P s t := by
  refine le_P (le_trans (b := 0) ?_ zero_le_one)
  have : (0:ℝ) = ∫ x in (0:ℝ)..1, (0:ℝ) := by simp
  conv_rhs => rw [this]
  refine intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
    (ph_int (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) le_rfl zero_le_one le_rfl) (by simp) ?_
  intro x hx
  have hx0 := hx.1
  have h1x : 0 < 1 - x := by linarith [hx.2]
  refine max_le ?_ le_rfl
  have : s^2 / x + t^2 / (1 - x) - (s + t)^2 = (s * (1 - x) - t * x)^2 / (x * (1 - x)) := by
    field_simp; ring
  have : 0 ≤ (s * (1 - x) - t * x)^2 / (x * (1 - x)) := by positivity
  linarith

/-- square roots of the values of the alternating family -/
noncomputable def S : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | (k+2) => P 1 (S k)

lemma F00 : F 1 0 0 = 1 := by simp [F, ph]
lemma P00 : P 0 0 = 1 := by
  refine le_antisymm (P_le zero_le_one ?_) (le_P ?_) <;> simp [F00]

lemma S_nonneg : ∀ k, 0 ≤ S k
  | 0 => le_rfl
  | 1 => zero_le_one
  | (_+2) => (P_pos _ _).le

lemma S_le_succ : ∀ k, S k ≤ S (k+1)
  | 0 => by simp [S]
  | 1 => by
      have := P_ge_add 1 0
      simpa [S] using this
  | (k+2) => P_mono zero_le_one (S_nonneg _) le_rfl (S_le_succ k)

lemma S_mono : Monotone S := monotone_nat_of_le_succ S_le_succ

lemma D_anti {i j : ℕ} (h : i ≤ j) : S (j+2) - S j ≤ S (i+2) - S i := by
  have := P_contr (s := 1) (S_nonneg i) (sub_nonneg.2 (S_mono h))
  rw [add_sub_cancel] at this
  simp only [S]; linarith

lemma tail_step (j n : ℕ) (δ : ℝ) (h0 : S (n+j+1) - S n ≤ δ) (h1 : S (n+1+j+1) - S (n+1) ≤ δ) :
    ∀ i, S (n+i+j+1) - S (n+i) ≤ δ
  | 0 => h0
  | 1 => h1
  | (i+2) => by
      have := D_anti (i := n+i) (j := n+i+j+1) (by omega)
      have h2 := tail_step j n δ h0 h1 i
      rw [show n + (i+2) + j + 1 = n+i+j+1+2 by ring, show n + (i+2) = n+i+2 by ring]
      linarith

lemma large_j (J : ℕ) (x0 : S (2*J+1) ≤ 2 * S J) (x1 : S (2*(J+1)+1) ≤ 2 * S (J+1))
    (y0 : S (2*J+2) ≤ S J + S (J+1)) (y1 : S (2*(J+1)+2) ≤ S (J+1) + S (J+1+1)) :
    ∀ i, S (2*(J+i)+1) ≤ 2 * S (J+i) ∧ S (2*(J+i)+2) ≤ S (J+i) + S (J+i+1)
  | 0 => ⟨x0, y0⟩
  | 1 => ⟨x1, y1⟩
  | (i+2) => by
      obtain ⟨h1, h2⟩ := large_j J x0 x1 y0 y1 i
      have a1 := D_anti (i := J+i) (j := 2*(J+i)+1) (by omega)
      have a2 := D_anti (i := J+i) (j := 2*(J+i)+1+2) (by omega)
      have b1 := D_anti (i := J+i) (j := 2*(J+i)+2) (by omega)
      have b2 := D_anti (i := J+i+1) (j := 2*(J+i)+2+2) (by omega)
      have e1 : 2*(J+(i+2))+1 = 2*(J+i)+1+2+2 := by ring
      have e2 : 2*(J+(i+2))+2 = 2*(J+i)+2+2+2 := by ring
      have e3 : J+(i+2) = J+i+2 := by ring
      have e4 : J+(i+2)+1 = J+i+1+2 := by ring
      rw [e1, e2, e4, e3]
      constructor <;> linarith

end Swarm
