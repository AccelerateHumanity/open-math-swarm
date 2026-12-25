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
lemma P_contr {s t r : ℝ} (_ht : 0 ≤ t) (hr : 0 ≤ r) : P s (t + r) ≤ P s t + r := by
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
lemma P_ge_shift {s t c e : ℝ} (_ht : 0 ≤ t) (hc : 0 ≤ c) (hce : c < e) (h1 : c * e ≤ s^2)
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


/-! ### Integer arithmetic certificates -/

/-- scale -/
def N : ℕ := 17592186044416

def hL (w : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, i => N / (2*i+1) + w * hL w n (i+1) / N
def hU (w : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => N * N / (N - w) + 1
  | n+1, i => N / (2*i+1) + 1 + w * hU w n (i+1) / N + 1
/-- lower bound for `N * log (b/a)` -/
def logL (a b : ℕ) : ℕ := let z := (b - a) * N / (b + a); 2 * z * hL (z * z / N) 45 0 / N
/-- upper bound for `N * log (b/a)` -/
def logU (a b : ℕ) : ℕ := let z := (b - a) * N / (b + a) + 1; 2 * z * hU (z * z / N + 1) 45 0 / N + 1

/-- real counterpart of the Horner scheme -/
noncomputable def hr (y T : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => T
  | n+1, i => 1 / (2*i+1) + y * hr y T n (i+1)

lemma hr_eq (y T : ℝ) : ∀ n i, hr y T n i =
    (∑ k ∈ Finset.range n, y^k / (2*((i+k : ℕ):ℝ)+1)) + y^n * T
  | 0, i => by simp [hr]
  | n+1, i => by
      rw [hr, hr_eq y T n (i+1), Finset.sum_range_succ']
      have : ∀ k, y^(k+1) / (2*((i+(k+1) : ℕ):ℝ)+1) = y * (y^k / (2*((i+1+k : ℕ):ℝ)+1)) := by
        intro k; rw [show i+(k+1) = i+1+k by ring]; ring
      simp_rw [this, ← Finset.mul_sum]
      simp; ring

lemma N_pos : (0:ℝ) < (N:ℝ) := by unfold N; norm_num

lemma ndiv_le (a b : ℕ) : ((a / b : ℕ) : ℝ) ≤ a / b := Nat.cast_div_le
lemma le_ndiv (a b : ℕ) (hb : 0 < b) : (a:ℝ) / b ≤ ((a / b : ℕ) : ℝ) + 1 := by
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  rw [div_le_iff₀ hb']
  have := Nat.lt_div_mul_add (a := a) hb
  have h2 : a ≤ (a / b + 1) * b := by nlinarith
  exact_mod_cast h2

lemma hL_le {w : ℕ} {y : ℝ} (hy : (w:ℝ) / N ≤ y) : ∀ n i, (hL w n i : ℝ) / N ≤ hr y 0 n i
  | 0, i => by simp [hL, hr]
  | n+1, i => by
      have hN := N_pos
      have ih := hL_le hy n (i+1)
      have a1 := ndiv_le N (2*i+1)
      have a2 := ndiv_le (w * hL w n (i+1)) N
      push_cast at a1 a2
      have a3 : (w:ℝ) / N * ((hL w n (i+1) : ℝ) / N) ≤ y * hr y 0 n (i+1) :=
        mul_le_mul hy ih (by positivity) (le_trans (by positivity) hy)
      rw [hL, hr]; push_cast
      rw [add_div]
      refine add_le_add ?_ (le_trans ?_ a3)
      · rw [div_le_iff₀ hN]; convert a1 using 1; ring
      · rw [div_le_iff₀ hN]; convert a2 using 1; field_simp

lemma le_hU {w : ℕ} {y : ℝ} (h0 : 0 ≤ y) (hy : y ≤ (w:ℝ) / N) (hw : w < N) :
    ∀ n i, hr y (1 / (1 - y)) n i ≤ (hU w n i : ℝ) / N
  | 0, i => by
      have hN := N_pos
      have hwr : (w:ℝ) < N := by exact_mod_cast hw
      have a1 := le_ndiv (N * N) (N - w) (by omega)
      rw [Nat.cast_sub hw.le] at a1
      push_cast at a1
      rw [hr, hU]; push_cast
      have h1 : 0 < 1 - (w:ℝ)/N := by rw [sub_pos, div_lt_one hN]; exact hwr
      refine (one_div_le_one_div_of_le h1 (by linarith)).trans ?_
      rw [le_div_iff₀ hN]
      refine le_trans (le_of_eq ?_) a1
      have : (N:ℝ) - w ≠ 0 := by linarith
      field_simp
  | n+1, i => by
      have hN := N_pos
      have hwr : (w:ℝ) < N := by exact_mod_cast hw
      have ih := le_hU h0 hy hw n (i+1)
      have a1 := le_ndiv N (2*i+1) (by omega)
      have a2 := le_ndiv (w * hU w n (i+1)) N (by unfold N; norm_num)
      push_cast at a1 a2
      have h1 : 0 < 1 - y := by
        have : (w:ℝ)/N < 1 := (div_lt_one hN).2 hwr
        linarith
      have hT : 0 ≤ 1/(1-y) := (one_div_pos.2 h1).le
      have hpos : 0 ≤ hr y (1/(1-y)) n (i+1) := by
        rw [hr_eq]
        exact add_nonneg (Finset.sum_nonneg fun k _ => by positivity) (mul_nonneg (pow_nonneg h0 _) hT)
      have a3 : y * hr y (1/(1-y)) n (i+1) ≤ (w:ℝ) / N * ((hU w n (i+1) : ℝ) / N) :=
        mul_le_mul hy ih hpos (h0.trans hy)
      have b1 : (1:ℝ) / (2*i+1) ≤ (((N / (2*i+1) : ℕ):ℝ) + 1) / N := by
        rw [le_div_iff₀ hN]; refine le_trans (le_of_eq ?_) a1; ring
      have b2 : (w:ℝ) / N * ((hU w n (i+1) : ℝ) / N) ≤ (((w * hU w n (i+1) / N : ℕ):ℝ) + 1) / N := by
        rw [le_div_iff₀ hN]; refine le_trans (le_of_eq ?_) a2; field_simp
      rw [hr, hU]; push_cast
      calc _ ≤ _ := add_le_add b1 (a3.trans b2)
        _ = _ := by ring

lemma sum_hr (z T : ℝ) (n : ℕ) : (∑ i ∈ Finset.range n, z^(2*i+1)/(2*i+1)) + z^(2*n+1) * T
    = z * hr (z^2) T n 0 := by
  rw [hr_eq, mul_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp; ring
  · ring

lemma ratio_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (1 + (b-a)/(b+a)) / (1 - (b-a)/(b+a)) = b / a := by
  have : b + a ≠ 0 := (show 0 < b + a by linarith).ne'
  have h2 : 1 - (b-a)/(b+a) = 2*a/(b+a) := by field_simp; ring
  have h3 : 1 + (b-a)/(b+a) = 2*b/(b+a) := by field_simp; ring
  rw [h2, h3]; field_simp

lemma ratio_mono {x y : ℝ} (h0 : 0 ≤ x) (h : x ≤ y) (h1 : y < 1) :
    log ((1+x)/(1-x)) ≤ log ((1+y)/(1-y)) := by
  have : 0 < 1 - y := by linarith
  have : 0 < 1 - x := by linarith
  refine log_le_log (by positivity) ?_
  exact div_le_div₀ (by linarith) (by linarith) (by linarith) (by linarith)

lemma logL_le {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) : (logL a b : ℝ) / N ≤ log ((b:ℝ) / a) := by
  have hN := N_pos
  have har : (0:ℝ) < a := by exact_mod_cast ha
  have hbr : (a:ℝ) ≤ b := by exact_mod_cast hab
  rw [← ratio_eq har hbr]
  set t := ((b:ℝ)-a)/(b+a) with ht
  have ht1 : t < 1 := by rw [ht, div_lt_one (by linarith)]; linarith
  unfold logL
  set z := (b - a) * N / (b + a) with hz
  have h1 : (z:ℝ) / N ≤ t := by
    have := ndiv_le ((b-a)*N) (b+a)
    rw [← hz] at this
    push_cast [Nat.cast_sub hab] at this
    rw [div_le_iff₀ hN]; refine this.trans (le_of_eq ?_); rw [ht]; ring
  have h0 : 0 ≤ (z:ℝ) / N := by positivity
  refine le_trans ?_ (ratio_mono h0 h1 ht1)
  have hs := sum_range_le_log_div h0 (h1.trans_lt ht1) 45
  have he := sum_hr ((z:ℝ)/N) 0 45
  rw [mul_zero, add_zero] at he
  rw [he] at hs
  have hw : ((z * z / N : ℕ) : ℝ) / N ≤ ((z:ℝ)/N)^2 := by
    have := ndiv_le (z*z) N
    push_cast at this
    rw [div_le_iff₀ hN]; refine this.trans (le_of_eq ?_); field_simp
  have hh := hL_le hw 45 0
  have hl := ndiv_le (2 * z * hL (z * z / N) 45 0) N
  push_cast at hl
  have := mul_le_mul_of_nonneg_left hh h0
  calc _ ≤ (2 * (z:ℝ) * hL (z * z / N) 45 0 / N) / N := by gcongr
    _ = 2 * ((z:ℝ)/N * ((hL (z * z / N) 45 0 : ℝ) / N)) := by ring
    _ ≤ _ := by linarith

/-- side condition for `logU` -/
def okU (a b : ℕ) : Bool :=
  let z := (b - a) * N / (b + a) + 1; decide (z < N) && decide (z * z / N + 1 < N)

lemma le_logU {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) (hok : okU a b = true) :
    log ((b:ℝ) / a) ≤ (logU a b : ℝ) / N := by
  have hN := N_pos
  have har : (0:ℝ) < a := by exact_mod_cast ha
  have hbr : (a:ℝ) ≤ b := by exact_mod_cast hab
  rw [← ratio_eq har hbr]
  set t := ((b:ℝ)-a)/(b+a) with ht
  have ht0 : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  unfold logU
  unfold okU at hok
  set z := (b - a) * N / (b + a) + 1 with hz
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  have h1 : t ≤ (z:ℝ) / N := by
    have := le_ndiv ((b-a)*N) (b+a) (by omega)
    push_cast [Nat.cast_sub hab] at this
    rw [le_div_iff₀ hN, hz]; push_cast; refine le_trans (le_of_eq ?_) this; rw [ht]; ring
  have h0 : 0 ≤ (z:ℝ) / N := by positivity
  have hz1 : (z:ℝ) / N < 1 := by rw [div_lt_one hN]; exact_mod_cast hok.1
  refine (ratio_mono ht0 h1 hz1).trans ?_
  have hs := log_div_le_sum_range_add h0 hz1 45
  have he := sum_hr ((z:ℝ)/N) (1/(1-((z:ℝ)/N)^2)) 45
  rw [mul_one_div] at he
  rw [he] at hs
  have hw : ((z:ℝ)/N)^2 ≤ ((z * z / N + 1 : ℕ) : ℝ) / N := by
    have := le_ndiv (z*z) N (by unfold N; norm_num)
    push_cast at this ⊢
    rw [le_div_iff₀ hN]; refine le_trans (le_of_eq ?_) this; field_simp
  have hh := le_hU (sq_nonneg _) hw hok.2 45 0
  have hl := le_ndiv (2 * z * hU (z * z / N + 1) 45 0) N (by unfold N; norm_num)
  push_cast at hl
  have := mul_le_mul_of_nonneg_left hh h0
  calc _ ≤ 2 * ((z:ℝ)/N * ((hU (z * z / N + 1) 45 0 : ℝ) / N)) := by linarith
    _ = (2 * (z:ℝ) * hU (z * z / N + 1) 45 0 / N) / N := by ring
    _ ≤ _ := by push_cast; gcongr

def UP (m s t a b : ℕ) : Bool :=
  (decide (0 < a) || (a == 0 && s == 0)) && decide (a ≤ b) && decide (b < N) && (a == 0 || okU a b)
  && okU (N-b) (N-a) &&
  decide (N^3 + s*s*(if a = 0 then 0 else logU a b) + t*t*logU (N-b) (N-a) ≤ m*m*(b-a))

def LOW (m s t a b : ℕ) : Bool :=
  decide (a ≤ b) && decide (b < N) && decide (m*m*(a*b) ≤ s*s*N^2) &&
  decide (m*m*((N-a)*(N-b)) ≤ t*t*N^2) &&
  decide (m*m*(b-a)*N^2 ≤ N^5 + m*m*(a*b*(if a = 0 then 0 else logL a b) + (N-a)*(N-b)*logL (N-b) (N-a)))

def SH (s c e : ℕ) : Bool :=
  decide (c < e) && decide (c*e ≤ s*s) &&
  decide ((e*e-c*c)*N ≤ 2*N^3 + 2*(c*e*(if c = 0 then 0 else logL c e)))

/-- the real number represented by `m` -/
noncomputable def R (m : ℕ) : ℝ := (m:ℝ) / N

lemma R_nonneg (m : ℕ) : 0 ≤ R m := div_nonneg (Nat.cast_nonneg _) N_pos.le

lemma R_sub_ratio {a b : ℕ} (ha : a ≤ N) (hb : b < N) :
    (1 - R a) / (1 - R b) = ((N - a : ℕ):ℝ) / ((N - b : ℕ):ℝ) := by
  have hN := N_pos
  have hb' : (b:ℝ) < N := by exact_mod_cast hb
  have : (N:ℝ) - b ≠ 0 := by linarith
  rw [Nat.cast_sub ha, Nat.cast_sub hb.le]; unfold R; field_simp

lemma R_ratio (a b : ℕ) : R b / R a = (b:ℝ) / a := by
  have hN := N_pos
  unfold R; field_simp

lemma UP_sound {m s t a b : ℕ} (h : UP m s t a b = true) : P (R s) (R t) ≤ R m := by
  have hN := N_pos
  simp only [UP, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have hab : R a ≤ R b := by unfold R; gcongr
  have hb1 : R b < 1 := by unfold R; rw [div_lt_one hN]; exact_mod_cast h3
  have l2 := le_logU (by omega) (by omega) h5
  rw [← R_sub_ratio (by omega) h3] at l2
  have h6' : (N:ℝ)^3 + s*s*((if a = 0 then 0 else logU a b : ℕ):ℝ) + t*t*(logU (N-b) (N-a) : ℝ)
      ≤ m*m*((b:ℝ)-a) := by
    rw [← Nat.cast_sub h2]; exact_mod_cast h6
  have fin : ∀ l1 : ℝ, R s ^2 * l1 ≤ R s^2 * (((if a = 0 then 0 else logU a b : ℕ):ℝ)/N) →
      1 ≤ R m^2*(R b - R a) - R s^2*l1 - R t^2 * log ((1 - R a)/(1 - R b)) := by
    intro l1 hl
    have := mul_le_mul_of_nonneg_left l2 (sq_nonneg (R t))
    have e : 1 + R s^2 * (((if a = 0 then 0 else logU a b : ℕ):ℝ)/N) + R t^2 * ((logU (N-b) (N-a) : ℝ)/N)
        ≤ R m^2*(R b - R a) := by
      have := div_le_div_of_nonneg_right h6' (pow_pos hN 3).le
      refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> unfold R <;> field_simp
    linarith
  rcases Nat.eq_zero_or_pos a with h0 | h0
  · subst h0
    have hs : s = 0 := by omega
    subst hs
    have hR : R 0 = 0 := by simp [R]
    refine P_le_cert (a := R 0) (b := R b) (R_nonneg _) (Or.inr ⟨hR, hR⟩) hab hb1 (fin _ ?_)
    simp [hR]
  · have ha0 : 0 < R a := div_pos (by exact_mod_cast h0) hN
    refine P_le_cert (a := R a) (b := R b) (R_nonneg _) (Or.inl ha0) hab hb1 (fin _ ?_)
    have l1 := le_logU h0 h2 (by simpa [h0.ne'] using h4)
    rw [ite_eq_right h0.ne', R_ratio]
    exact mul_le_mul_of_nonneg_left l1 (sq_nonneg _)

lemma LOW_sound {m s t a b : ℕ} (h : LOW m s t a b = true) : R m ≤ P (R s) (R t) := by
  have hN := N_pos
  simp only [LOW, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h2, h3⟩, h4⟩, h5⟩, h6⟩ := h
  have hab : R a ≤ R b := by unfold R; gcongr
  have hb1 : R b < 1 := by unfold R; rw [div_lt_one hN]; exact_mod_cast h3
  have l2 := logL_le (a := N-b) (b := N-a) (by omega) (by omega)
  rw [← R_sub_ratio (by omega) h3] at l2
  have h4' : (m:ℝ)*m*(a*b) ≤ s*s*(N:ℝ)^2 := by exact_mod_cast h4
  have h5' : (m:ℝ)*m*((N-a)*(N-b)) ≤ t*t*(N:ℝ)^2 := by
    rw [← Nat.cast_sub h3.le, ← Nat.cast_sub (h2.trans h3.le)]; exact_mod_cast h5
  have h6' : (m:ℝ)*m*(b-a)*(N:ℝ)^2 ≤ (N:ℝ)^5 + m*m*(a*b*((if a = 0 then 0 else logL a b : ℕ):ℝ)
      + (N-a)*(N-b)*(logL (N-b) (N-a) : ℝ)) := by
    rw [← Nat.cast_sub h3.le, ← Nat.cast_sub (h2.trans h3.le), ← Nat.cast_sub h2]; exact_mod_cast h6
  have l1 : R a * R b * (((if a = 0 then 0 else logL a b : ℕ):ℝ)/N) ≤ R a * R b * log (R b / R a) := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · subst h0; simp [R]
    · rw [ite_eq_right h0.ne', R_ratio]
      exact mul_le_mul_of_nonneg_left (logL_le h0 h2) (mul_nonneg (R_nonneg _) (R_nonneg _))
  have l3 := mul_le_mul_of_nonneg_left l2
    (mul_nonneg (show 0 ≤ 1 - R a by linarith) (show 0 ≤ 1 - R b by linarith))
  refine le_P_cert (R_nonneg a) hab hb1 ?_ ?_ ?_
  · have := div_le_div_of_nonneg_right h4' (pow_pos hN 4).le
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> unfold R <;> field_simp
  · have := div_le_div_of_nonneg_right h5' (pow_pos hN 4).le
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> unfold R <;> field_simp
  · have e : R m^2*(R b - R a) ≤ 1 + R m^2*(R a * R b * (((if a = 0 then 0 else logL a b : ℕ):ℝ)/N)
        + (1 - R a) * (1 - R b) * ((logL (N-b) (N-a) : ℝ)/N)) := by
      have := div_le_div_of_nonneg_right h6' (pow_pos hN 5).le
      refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> unfold R <;> field_simp
    have := mul_le_mul_of_nonneg_left (add_le_add l1 l3) (sq_nonneg (R m))
    linarith

lemma SH_sound {s c e : ℕ} {t : ℝ} (ht : 0 ≤ t) (h : SH s c e = true) :
    t + (R c + R e) / 2 ≤ P (R s) t := by
  have hN := N_pos
  simp only [SH, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  have hce : R c < R e := by unfold R; gcongr
  have h2' : (c:ℝ)*e ≤ s*s := by exact_mod_cast h2
  have h3' : ((e:ℝ)*e-c*c)*N ≤ 2*(N:ℝ)^3 + 2*(c*e*((if c = 0 then 0 else logL c e : ℕ):ℝ)) := by
    have : c*c ≤ e*e := Nat.mul_le_mul h1.le h1.le
    have q : ((e*e-c*c : ℕ):ℝ) = (e:ℝ)*e-c*c := by rw [Nat.cast_sub this]; push_cast; ring
    rw [← q]; exact_mod_cast h3
  have l1 : R c * R e * (((if c = 0 then 0 else logL c e : ℕ):ℝ)/N) ≤ R c * R e * log (R e / R c) := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · subst h0; simp [R]
    · rw [ite_eq_right h0.ne', R_ratio]
      exact mul_le_mul_of_nonneg_left (logL_le h0 h1.le) (mul_nonneg (R_nonneg _) (R_nonneg _))
  refine P_ge_shift ht (R_nonneg _) hce ?_ ?_
  · have := div_le_div_of_nonneg_right h2' (pow_pos hN 2).le
    refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> unfold R <;> field_simp
  · have e' : (R e^2 - R c^2)/2 ≤ 1 + R c * R e * (((if c = 0 then 0 else logL c e : ℕ):ℝ)/N) := by
      have := div_le_div_of_nonneg_right h3' (mul_pos two_pos (pow_pos hN 3)).le
      refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> unfold R <;> field_simp
    linarith
/-- `(lower, upper, a, b, a', b')`: bounds for `S k` (scale `2^44`) and their certificates -/
def tab : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := [(0,0,0,0,0,0),
  (17592186044416,17592186044416,0,0,0,0),
  (31204160616040,31204160616555,0,12000607647970,0,12000607647785),
  (44112378227501,44112378229554,3490495813122,14101690231294,3490495813554,14101690230862),
  (57046961369401,57046961371952,2575913171522,11425704399295,2575913171862,11425704398807),
  (69642737751060,69642737755133,2057236340607,9599384296971,2057236340924,9599384296617),
  (82389281037524,82389281042102,1710416069192,8249659860245,1710416069456,8249659859887),
  (94862350129954,94862350136058,1468735313401,7246827778670,1468735313647,7246827778392),
  (107519604964430,107519604971045,1284788804332,6448699992142,1284788804546,6448699991863),
  (119926752505505,119926752513645,1144425424936,5819150532420,1144425425136,5819150532194),
  (132531677860658,132531677871362,1030160190637,5293404487641,1030160190939,5293404486944),
  (144897585993523,144897586005800,938294873299,4862029538091,938294873583,4862029537445),
  (157468074077086,157468074091924,860331377924,4489814955218,860331378194,4489814954653),
  (169805716583157,169805716599569,795475843173,4175876319209,795475843426,4175876318687),
  (182351801915139,182351801934175,738848547058,3898555261569,738848547303,3898555261092),
  (194668848820441,194668848840988,690592673371,3659858955237,690592673599,3659858954801),
  (207196728228157,207196728251328,647579337134,3445247823540,647579337353,3445247823147),
  (219498093998372,219498094023119,610260615150,3257634736572,610260615359,3257634736189),
  (232011864961076,232011864988448,576469150037,3086617226501,576469150238,3086617226151),
  (244300889044951,244300889073836,546740804074,2935267287567,546740804264,2935267287243),
  (256803402993779,256803403025288,519487272276,2795778598893,519487272458,2795778598594),
  (269082458741906,269082458779090,495243252068,2671098447749,495243252363,2671098446896),
  (281575780422473,281575780462409,472794341079,2555149842801,472794341366,2555149841973),
  (293846615427985,293846615473594,452642658066,2450656096354,452642658348,2450656095590),
  (306332288259456,306332288307690,433828695507,2352747992083,433828695775,2352747991368),
  (318596226816415,318596226870320,416812198753,2263901667810,416812199016,2263901667146),
  (331075434972148,331075435028679,400815091079,2180124297009,400815091333,2180124296371),
  (343333504723188,343333504785517,386253840528,2103652749085,386253840780,2103652748475),
  (355807176714700,355807176779656,372484109282,2031150384034,372484109526,2031150383446),
  (368060191191007,368060191261760,359881719892,1964634446143,359881720131,1964634445592),
  (380529068599376,380529068672757,347903800600,1901272589418,347903800832,1901272588885),
  (392777682898664,392777682977842,336889374182,1842885341668,336889374410,1842885341166),
  (405242367446356,405242367528418,326374425221,1787036523186,326374425447,1787036522674),
  (417487116904164,417487116991767,316665226390,1735372473949,316665226607,1735372473489),
  (429948103577052,429948103667539,307360306813,1685774110831,307360307024,1685774110383),
  (442189431309481,442189431405765,298737019543,1639734279003,298737019755,1639734278556),
  (454647132215029,454647132314198,290444370972,1595391817542,290444371178,1595391817107),
  (466885409168819,466885409273785,282734249786,1554104476895,282734249989,1554104476480),
  (479340171076540,479340171184391,275297016733,1514223835022,275297016930,1514223834618),
  (491575710907481,491575711020873,268362140945,1476988644706,268362141135,1476988644340),
  (504027828379259,504027828495793,261654309256,1440928110306,261654309445,1440928109929),
  (516260898673772,516260898804038,255383223147,1407175957402,255383223456,1407175956413),
  (528710624051594,528710624184747,249302390598,1374411304402,249302390895,1374411303454),
  (540941454956471,540941455104122,243604042544,1343674934006,243604042851,1343674933049),
  (553389006069333,553389006219360,238066132784,1313773704365,238066133076,1313773703464),
  (565617796951290,565617797116326,232865407823,1285665900902,232865408121,1285665900009),
  (578063363139298,578063363306199,227800744201,1258268159985,227800744485,1258268159143),
  (590290287849131,590290288031039,223035121582,1232465307849,223035121864,1232465307047),
  (602734034727470,602734034911756,218385469289,1207269048820,218385469572,1207269047995),
  (614959245779184,614959245977964,214002487760,1183498585574,214002488035,1183498584819),
  (627401319045711,627401319246613,209718796648,1160248522734,209718796913,1160248522008),
  (639624950973251,639624951189415,205674108449,1138279250523,205674108722,1138279249780),
  (652065479481303,652065479699589,201714770019,1116758118427,201714770287,1116758117694),
  (664287651559820,664287651792856,197970630055,1096392641088,197970630315,1096392640418),
  (676726749820146,676726750055304,194300117124,1076414368180,194300117378,1076414367518),
  (688947568290949,688947568540857,190824197596,1057483130276,190824197849,1057483129641),
  (701385338525526,701385338777557,187411991894,1038887432894,187411992142,1038887432267),
  (713604898429561,713604898696853,184176443686,1021243976759,184176443938,1021243976127),
  (726041432270316,726041432539220,180996182769,1003892039862,180996183010,1003892039266),
  (738259818970052,738259819253960,177976885460,987409200825,177976885698,987409200266),
  (750695198873725,750695199159502,175005678261,971180199060,175005678496,971180198492),
  (762912489324924,762912489626216,172181635988,955747029121,172181636228,955747028548),
  (775346789759173,775346790062334,169399509428,940535302984,169399509663,940535302416),
  (787563053580319,787563053898995,166752360644,926054564604,166752360877,926054564057),
  (799996342024078,799996342345648,164141808803,911767312848,164141809042,911767312254),
  (812211642400921,812211642736469,161655425487,898153424071,161655425710,898153423574),
  (824643980192867,824643980532846,159201039949,884708804702,159201040182,884708804133),
  (836858374647682,836858375000615,156861197857,871886143190,156861198079,871886142689),
  (849289817709682,849289818068070,154549362563,859211701660,154549362791,859211701116),
  (861503358758832,861503359129149,152343468306,847113196172,152343468523,847113195691),
  (873933958215846,873933958591619,150162106194,835144556607,150162106408,835144556133),
  (886146693934561,886146694323287,148078969890,823710511437,148078970111,823710510929),
  (898576496648301,898576497041459,146017331347,812390280883,146017331557,812390280428),
  (910788471157964,910788471565100,144046976377,801567388599,144046976594,801567388110),
  (923217520188321,923217520598865,142095461662,790844234976,142095461867,790844234538),
  (935428774078680,935428774503201,140228964477,780584744096,140228964680,780584743671),
  (947857109084342,947857109512271,138378973921,770412616454,138378974122,770412616033),
  (960067679780806,960067680222713,136608328610,760673625849,136608328810,760673625440),
  (972495337368442,972495337814781,134852135659,751011092002,134852135863,751011091553),
  (984705259452826,984705259912119,133170138938,741753949972,133170139133,741753949577),
  (997132273482565,997132273947314,131500782043,732563631441,131500782243,732563631008),
  (1009341578974180,1009341579450859,129900935067,723753422303,129900935258,723753421922),
  (1021767980811406,1021767981310950,128312125250,715001510330,128312125569,715001509252),
  (1033976699414244,1033976699925717,126788549539,706606613478,126788549855,706606612416),
  (1046402518231348,1046402518749302,125274591071,698262452629,125274591265,698262452235),
  (1058610677535771,1058610678081013,123821956209,690254162567,123821956513,690254161583),
  (1071035940422562,1071035940977358,122377678200,682289891609,122377678523,682289890519),
  (1083243566147432,1083243566729515,120991139353,674642089757,120991139674,674642088692),
  (1095668298361652,1095668298950217,119611836769,667032329637,119611837065,667032328701),
  (1107875414476454,1107875415093330,118286980637,659721199059,118286980940,659721198107),
  (1120299639591795,1120299640217201,116968362757,652442783623,116968363070,652442782605),
  (1132506268485457,1132506269137126,115701160581,645446560799,115701160879,645446559879),
  (1144930008538080,1144930009198279,114439306600,638478299362,114439306895,638478298453),
  (1157136171155004,1157136171841466,113226073072,631777057975,113226073366,631777057085),
  (1169559446774454,1169559447467909,112017392914,625099529948,112017393194,625099529122),
  (1181765162736216,1181765163459518,110854750408,618674990558,110854750710,618674989626),
  (1194187993262691,1194187993989915,109695950606,612270364103,109695950886,612270363286),
  (1206393280977185,1206393281737327,108580797727,606105727332,108580798026,606105726429),
  (1218815684566833,1218815685328849,107468851389,599957600217,107468851672,599957599390),
  (1231020561326382,1231020562123364,106398335243,594037400174,106398335537,594037399299),
  (1243442555046055,1243442555844911,105330455624,588130659158,105330455915,588130658289),
  (1255647037115803,1255647037947576,104301947442,582440633482,104301947720,582440632701),
  (1268068637028520,1268068637864215,103275564588,576761330119,103275564875,576761329275),
  (1280272739726235,1280272740591775,102286638087,571288305387,102286638355,571288304662),
  (1292693960968421,1292693961840955,101299378147,565823545896,101299378431,565823545077),
  (1304897698736695,1304897699637027,100347790434,560555335414,100347790705,560555334677),
  (1317318555588130,1317318556495455,99397457317,555293182761,99397457584,555293182030),
  (1329521942059828,1329521942994951,98481131878,550218495849,98481132145,550218495132),
  (1341942448007113,1341942448949230,97565690854,545147882909,97565691118,545147882199),
  (1354145496064813,1354145497034727,96682702417,540256243953,96682702680,540256243257),
  (1366565663859068,1366565664838025,95800265606,535366895439,95800265878,535366894685),
  (1378768385689144,1378768386693849,94948826597,530648571718,94948826857,530648571040),
  (1391188227398550,1391188228412299,94097639978,525930934432,94097640235,525930933761),
  (1403390634540467,1403390635582011,93276088382,521376871638,93276088650,521376870918),
  (1415810161598196,1415810162648784,92454520071,516822052471,92454520336,516822051757),
  (1428012264989517,1428012266067900,91661308698,512423816020,91661308962,512423815318),
  (1440431488237529,1440431489322909,90867838548,508023525612,90867838799,508023524976),
  (1452633298255075,1452633299368249,90101525180,503773249063,90101525430,503773248438),
  (1465052227984205,1465052229106425,89334735312,499519751755,89334735571,499519751076),
  (1477253754481752,1477253755631765,88593974001,495410089481,88593974258,495410088814),
  (1489672400468451,1489672401625463,87852540457,491296157218,87852540702,491296156613),
  (1501873652811314,1501873653998166,87136073596,487320242114,87136073850,487320241464),
  (1514292024351380,1514292025545232,86418758550,483339114231,86418758802,483339113584),
  (1526493011448182,1526493012671873,85725409785,479490519138,85725410036,479490518502),
  (1538911117387771,1538911118622559,85031054732,475635864706,85031055001,475635863964),
  (1551111847719670,1551111848980201,84359722462,471908567936,84359722710,471908567316),
  (1563529696483843,1563529697753423,83687242007,468174451922,83687242243,468174451362),
  (1575730178131460,1575730179426782,83036893500,464562805998,83036893735,464562805446),
  (1588147777750499,1588147779054871,82385269534,460943659562,82385269767,460943659014),
  (1600348018418754,1600348019750916,81754935718,457442362069,81754935960,457442361476),
  (1612765376552458,1612765377891621,81123212422,453932953993,81123212652,453932953458),
  (1624965383593513,1624965384966611,80511982991,450537021968,80511983249,450537021284),
  (1637382507553645,1637382508933744,79899262053,447132433944,79899262309,447132433264),
  (1649582287988121,1649582289396010,79306281179,443837179605,79306281406,443837179091),
  (1661999184759187,1661999186180222,78711717564,440532782989,78711717817,440532782324),
  (1674198745295807,1674198746738488,78136179676,437333793335,78136179900,437333792833),
  (1686615421554304,1686615423016275,77558977781,434125227872,77558978032,434125227221),
  (1698814768608105,1698814770085578,77000124100,431018343883,77000124321,431018343391),
  (1711231230740374,1711231232239185,76439534142,427901498809,76439534372,427901498273),
  (1723430370449607,1723430371963920,75896649252,424882797853,75896649480,424882797322),
  (1735846624568410,1735846626108157,75351963976,421853794503,75351964221,421853793880),
  (1748045562810242,1748045564361395,74824372870,418919573244,74824373096,418919572724),
  (1760461614770173,1760461616344712,74294924677,415974748330,74294924893,415974747865),
  (1772660357175290,1772660358763283,73781989788,413121508459,73781990012,413121507949),
  (1785076212587116,1785076214202591,73267147855,410257400109,73267148095,410257399509),
  (1797274764553320,1797274766178153,72768266670,407481833372,72768266891,407481832873),
  (1809690428797337,1809690430447604,72267434627,404695166471,72267434838,404695166026),
  (1821888795502217,1821888797161842,71782037131,401994142940,71782037341,401994142497),
  (1834304273707938,1834304275427814,71294650559,399281817732,71294650913,399281816501),
  (1846502460153460,1846502461854022,70822197198,396652373231,70822197431,396652372658),
  (1858917757276778,1858917759066262,70347721683,394011452805,70347722034,394011451600),
  (1871115768234785,1871115769972188,69887701352,391450778118,69887701566,391450777647),
  (1883530889068831,1883530890893106,69425630367,388878478685,69425630574,388878478279),
  (1895728729091361,1895728730863557,68977558480,386383909992,68977558684,386383909575),
  (1908143678178355,1908143680076334,68527411664,383877590608,68527412024,383877589355),
  (1920341351672829,1920341353518730,68090828517,381446599860,68090828872,381446598602),
  (1932756133477424,1932756135412243,67652150096,379003752889,67652150307,379003752461),
  (1944953644650147,1944953646565657,67226619272,376633939350,67226619608,376633938205),
  (1957368263371724,1957368265380246,66798976276,374252183437,66798976629,374252182227),
  (1969565616367423,1969565618319773,66384083209,371941265676,66384083416,371941265252),
  (1981980076046740,1981980078128966,65967064294,369618336603,65967064644,369618335416),
  (1994177274759899,1994177276781858,65562414868,367364145431,65562415198,367364144326),
  (2006591579352462,2006591581504295,65155628875,365097889605,65155629207,365097888527),
  (2018788627565849,2018788629661512,64760848195,362898361177,64760848538,362898360008),
  (2031202780850956,2031202783069324,64363922935,360686728899,64363923253,360686727905),
  (2043399682209859,2043399684375130,63978654246,358539897961,63978654571,358539896898),
  (2055813687830282,2055813690118257,63591235304,356380937571,63591235631,356380936533),
  (2068010445849092,2068010448088066,63215138806,354284932195,63215139144,354284931069),
  (2080424307317576,2080424309679253,62836888630,352176783513,62836888970,352176782412),
  (2092620925385981,2092620927694563,62469640563,350129819194,62469640884,350129818170),
  (2105034646091360,2105034648534931,62100237331,348070709014,62100237697,348070707770),
  (2117231127480179,2117231129870656,61741528922,346071084249,61741529284,346071083001),
  (2129644710693138,2129644713218603,61380665829,344059320224,61380666193,344059319003),
  (2141841058559815,2141841061023995,61030202595,342105410874,61030202925,342105409809),
  (2154254507438321,2154254510037488,60677586741,340139378359,60677587073,340139377319),
  (2166450724832105,2166450727369988,60335087489,338229634297,60335087817,338229633252),
  (2178864042426528,2178864045107588,59990439230,336307791183,59990439588,336307790004)]

/-- for each `j ≠ 1`, `j < 86`: a shift certificate `(c,e)` and certificates for the first `n` -/
def rows : List (ℕ × ℕ × ℕ × List (ℕ × ℕ)) := [(0,0,24879108095801,[(0,8789324451919),(0,7073155379100),(0,5788078131566),(0,5022337233816),(0,4322108037773),(0,3898125349922),(0,3451744130930),(0,3187209219823),(0,2874589233356),(0,2696617726781),(0,2463534251454),(0,2337463798868),(0,2155751130669),(0,2063062545676),(0,1916589074816),(0,1846523996794),(0,1725358394849),(0,1671258895128),(0,1568936988888),(0,1526473543956),(0,1438597504931),(0,1404840236093),(0,1328308227482),(0,1301208366435),(0,1233766132833),(0,1211851200102),(0,1151818534064),(0,1134005295193),(0,1080102485684),(0,1065577936398),(0,1016811900925),(0,1004955145967),(0,960542530536),(0,950872103375),(0,910186023068),(0,902323512420),(0,864855838657),(0,858500245072),(0,823834371356),(0,818743690506),(0,786534517103),(0,782512289439),(0,752471279773),(0,749356623473),(0,721240487264),(0,718900607777),(0,692502619136),(0,690827111765),(0,665970369852),(0,664866837216)]),
  (2,17037723682276,57149632066954,[(4892300955695,12699885088721),(4014682174540,11057884054000),(3462608972732,9671045313499),(2997747656592,8695493511511),(2689299022365,7791003267842),(2396997142271,7157440048012),(2201354199512,6520072139264),(1998708288648,6080372448101),(1864532120806,5605187494779),(1714775881456,5284904487131),(1617718648683,4915511475219),(1501925403188,4673588575776),(1428947197786,4377104746584),(1336337475378,4189171013796),(1279828758109,3945142257913),(1203793723423,3795867148358),(1159019457921,3590898467934),(1095272381069,3470179166619),(1059135144705,3295124761475),(1004768688463,3196045730183),(975159385450,3044442432426),(928129003678,2962118076643),(903563434157,2829264866409),(862387484923,2760150574795),(841792036598,2642543345460),(805369264411,2584008273188),(787948956659,2478979498439),(755442919682,2429032270398),(740597136139,2334513784224),(711360517753,2291621008187),(698627486279,2205983412419),(672151068126,2168946413015),(661170278616,2090887667892),(637047659965,2058756813839),(627533815361,1987223261961),(605436472134,1959237194420),(597161052434,1893366490319),(576820355500,1868908222968),(569598325271,1807987377189),(550792346283,1786552062736),(544472410044,1729986116288),(527016087396,1711157024195),(521473438073,1658445330343),(505211140273,1641875709014),(500341989270,1592593744566),(485141819914,1577992953010),(480859219847,1531778206962),(466608603619,1518900995152),(462839222216,1475441902762),(449441446982,1464080039521),(446123049392,1423107219904),(433494530180,1413082892560),(430573995602,1374362146295),(418642089900,1365522711441)]),
  (3,27170191921633,71618997702230,[(5563655448338,12028530596078),(4841734407795,10759306528144),(4298373879183,9741463952020),(3859977096622,8882525095453),(3509711659865,8172723847096),(3213797318494,7557132686899),(2968479937551,7035935207699),(2754857541413,6574175587765),(2573203389545,6175804322893),(2411563949969,5816958877165),(2271524603866,5502773171724),(2144872903577,5216012343135),(2033562946066,4961955310310),(1931607869100,4727592646290),(1840979509240,4517943898698),(1757116546255,4322842393577),(1681878767762,4146908850320),(1611671238042,3981975261661),(1548200068821,3832235808703),(1488555409346,3690979570042),(1434284124600,3561992479560),(1382979844342,3439658330313),(1336039001147,3327390193712),(1291436330022,3220415345248),(1250431697070,3121813695705),(1211295487131,3027476468902),(1175165866645,2940188929164),(1140547376693,2856374569254),(1108470647420,2778559166368),(1077628977799,2703599702091),(1048958281175,2633793633778)]),
  (4,37855790486289,85967186513963,[(6086272639387,11505913405029),(5425886714931,10568042152633),(4960355488368,9670959160642),(4509607973016,9007013837596),(4192104111042,8332359085939),(3861980648079,7842859585944),(3632528796857,7316487991055),(3378822785792,6943420228552),(3206059672922,6520359527344),(3004076731667,6228353300536),(2869936199050,5880067536744),(2704715705919,5646527914759),(2598041717215,5354115752748),(2459957189969,5164003275136),(2373486179706,4914468529838),(2256046312404,4757415580001),(2184846747052,4541532387489),(2083506509609,4410175506715),(2024114123952,4221213149403),(1935591164243,4110187299704),(1885502532179,3943118569147),(1807364052169,3848427726483)]),
  (5,48590836736587,99815340649715,[(6371767884870,11220418159546),(5824940960386,10392373091730),(5374056459445,9686891844269),(4982941098692,9059107586416),(4651309693390,8515754080240),(4356862201408,8025122645549),(4102197386340,7594745563855),(3872190090085,7201355157518),(3670265479317,6852415920790),(3485476638205,6530216264387),(3321338617899,6241764219720),(3169547474391,5973150193858),(3033439036208,5730791821109),(2906486995134,5503479525138),(2791759683763,5297024746098),(2683984429989,5102198849600),(2585946643245,4924241636685),(2493291661782,4755419094407),(2408535544848,4600452325809)]),
  (6,59687117514189,113726276496554,[(6671619173945,10920566870471),(6150316601769,10272199689938),(5771276842291,9605416822189),(5373529350567,9106586819410),(5088913892982,8568295485435),(4773679385501,8175369814498),(4552832672125,7731241870907),(4295776817051,7415454690077),(4120056167900,7042180183387),(3905720306116,6784054243240),(3763098096006,6465380948406),(3581144248842,6251348051987),(3463501393137,5975639942658),(3306732386832,5795996022519),(3208386892936,5554716997026),(3071626413988,5402356545674)]),
  (7,70714975093158,127255442855080,[(6826270244261,10765915800155),(6389537367425,10152948347422),(6012850174901,9613587610029),(5673344953764,9119432162769),(5375774736960,8680329695737),(5103805063573,8274309286858),(4862476679210,7910411415928),(4639487030789,7571236629026),(4439672513790,7264990586628),(4253405166545,6977583997972),(4085153545570,6716418309098),(3927159867312,6469859954814),(3783488998738,6244569860585),(3647745072693,6030780068840)]),
  (8,82039417189469,140913549212107,[(7032145402875,10560040641541),(6601061250585,10068871209489),(6286276156465,9536112983493),(5936142959577,9139218028841),(5686043561442,8690284232566),(5394859625354,8364581107853),(5191937636945,7980756963976),(4945200575950,7709841985519),(4777762005946,7377499177911),(4565468221094,7149500447700),(4425384422911,6858538202500),(4240384039321,6664695929674)]),
  (9,93245442047468,154242670209180,[(7125352436063,10466833608353),(6762379389110,9980922522028),(6440818271600,9544648625865),(6144069603809,9137450672670),(5878432139378,8769379620190),(5631008343518,8423644778171),(5407666025973,8109249211920),(5198057065672,7812262108626),(5007538343163,7540759822183),(4827601094400,7283011254067),(4663097341998,7046275008713)]),
  (10,104718179738871,167732533931040,[(7281489674980,10310696369436),(6912949428147,9918021329224),(6645890287425,9472932823636),(6334350935993,9145160673508),(6114168336238,8759117714592),(5846553857405,8482524826229),(5662370301738,8144198862997),(5429431311617,7908520781406),(5273501038971,7609257481766),(5068480957570,7406712976167)]),
  (11,116045989449971,180922326794012,[(7340475741219,10251710303197),(7030063057863,9849567208470),(6750149848847,9483469426432),(6487667071283,9137332881442),(6249252930163,8820667318656),(6024207365937,8519862747392),(5818561005985,8243442854506),(5623367251035,7979759362611)]),
  (12,127624194693218,194290701796540,[(7466622216368,10125563828048),(7143832190228,9800302680932),(6913211763048,9416996655382),(6632675353150,9139164660220),(6437518172665,8799712578026),(6190865976370,8560469248432)]),
  (13,139041449024673,207376876364295,[(7504401424081,10087784620335),(7233268821699,9744963547115),(6985680604123,9429698608710),(6750812287860,9128775431674),(6535192340388,8850998158211),(6329642457435,8584902467725)]),
  (14,150699199128649,220652663408377,[(7610864893698,9981321150718),(7322938874920,9705069533407),(7120936914493,9367614080345),(6865554879094,9127553892683)]),
  (15,162185438886099,233658218400252,[(7634492713548,9957693330868),(7393809236622,9659054365400),(7171952560867,9382292640731),(6959649903928,9116183754596)]),
  (16,173905718527915,246860681473448,[(7727250913484,9864935130932),(7466745229679,9625914422863)]),
  (17,185447086713240,259801402773516,[(7740901804507,9851284239909),(7524508836561,9586808592744)]),
  (18,197218056846077,272944102294533,[]),
  (19,208804683145873,285831349605466,[]),
  (20,220617735686840,298924234641472,[]),
  (21,232242311533208,311766487010440,[]),
  (22,244090968332490,324817098565457,[]),
  (23,255747912852185,337620872189170,[]),
  (24,267627161779956,350635078313263,[]),
  (25,279312105300113,363405501640380,[]),
  (26,291217979205101,376387968697240,[]),
  (27,302927428566107,389129158830443,[]),
  (28,314856727038260,402083665772709,[]),
  (29,326587840426681,414798983824976,[]),
  (30,338537939520110,427728638785228,[]),
  (31,350288370144911,440420868435827,[]),
  (32,362257088427588,453328262216369,[]),
  (33,374024873044648,465999737827657,[]),
  (34,386010374928873,478887055307829,[]),
  (35,397793852489514,491539755923610,[]),
  (36,409794576948443,504408858627053,[]),
  (37,421592328024583,517044478287470,[]),
  (38,433606935027828,529896966688596,[]),
  (39,445417735902219,542516967950074,[]),
  (40,457445065490469,555354229271126,[]),
  (41,469267852803668,567959884541850,[]),
  (42,481306893353639,580783129938911,[]),
  (43,493140736532605,593375553895462,[]),
  (44,505190599820149,606185847768963,[]),
  (45,517034679237473,618766023002147,[]),
  (46,529094580607214,631564306363343,[]),
  (47,540948170143329,644133103978225,[]),
  (48,553017412567771,656920213289165,[]),
  (49,564879865516253,669478409573499,[]),
  (50,576957826654878,682255092055970,[]),
  (51,588828564227628,694803382102645,[]),
  (52,600914685826598,707570308327381,[]),
  (53,612793187698382,720109317253672,[]),
  (54,624886966835681,732867091529631,[]),
  (55,636772763304509,745397383812427,[]),
  (56,648873745104184,758146552859972,[]),
  (57,660766410543866,770668640127931,[]),
  (58,672874182070243,783409700376011,[]),
  (59,684773329425169,795924047975271,[]),
  (60,696887514532604,808657451679611,[]),
  (61,708792790659806,821164484223787,[]),
  (62,720913045622184,833890644698621,[]),
  (63,732824127327286,846390750839475,[]),
  (64,744950137108311,859110046920367,[]),
  (65,756866727753654,871603583370556,[]),
  (66,768998202807263,884316363264843,[]),
  (67,780920029394858,896803658311651,[]),
  (68,793056702906880,909510242853476,[]),
  (69,804983513557769,921991599378260,[]),
  (70,817125139057037,934692284949187,[]),
  (71,829056700823452,947167983068850,[]),
  (72,841203050103889,959863044036335,[]),
  (73,853139147062294,972333343318418,[]),
  (74,865290008368136,985023034278927,[]),
  (75,877230439950490,997488175875958,[]),
  (76,889385616385208,1010172733484583,[]),
  (77,901330195913243,1022632941767555,[]),
  (78,913489504039529,1035312586520962,[]),
  (79,925438057432786,1047768070687782,[]),
  (80,937601326036411,1060443008349874,[]),
  (81,949553690669621,1072893963817844,[]),
  (82,961720759648393,1085564386682535,[]),
  (83,973676783337733,1098010996274316,[]),
  (84,985847502792691,1110677084479479,[]),
  (85,997807042877625,1123119519532402,[])]

def lo (k : ℕ) : ℕ := (tab.getD k (0,0,0,0,0,0)).1
def hi (k : ℕ) : ℕ := (tab.getD k (0,0,0,0,0,0)).2.1

def recOK (k : ℕ) : Bool :=
  match tab.getD (k+2) (0,0,0,0,0,0) with
  | (l, u, a, b, a', b') =>
    if k = 0 then UP u 0 N a b && LOW l 0 N a' b' else UP u N (hi k) a b && LOW l N (lo k) a' b'

lemma rec_all : (List.range 175).all recOK = true := by decide +kernel

lemma R0 : R 0 = 0 := by simp [R]
lemma RN : R N = 1 := div_self N_pos.ne'

lemma bounds : ∀ k, k < 177 → R (lo k) ≤ S k ∧ S k ≤ R (hi k)
  | 0, _ => by
      have : lo 0 = 0 ∧ hi 0 = 0 := by decide +kernel
      rw [this.1, this.2, R0]; simp [S]
  | 1, _ => by
      have : lo 1 = N ∧ hi 1 = N := by decide +kernel
      rw [this.1, this.2, RN]; simp [S]
  | (k+2), hk => by
      have h := List.all_eq_true.1 rec_all k (List.mem_range.2 (by omega))
      have ih := bounds k (by omega)
      unfold recOK at h
      have e1 : lo (k+2) = (tab.getD (k+2) (0,0,0,0,0,0)).1 := rfl
      have e2 : hi (k+2) = (tab.getD (k+2) (0,0,0,0,0,0)).2.1 := rfl
      rw [e1, e2]
      generalize tab.getD (k+2) (0,0,0,0,0,0) = r at h ⊢
      obtain ⟨l, u, a, b, a', b'⟩ := r
      simp only at h ⊢
      by_cases h0 : k = 0
      · subst h0
        rw [ite_eq_left rfl, Bool.and_eq_true] at h
        have h1 := UP_sound h.1
        have h2 := LOW_sound h.2
        rw [R0, RN, P_symm] at h1 h2
        exact ⟨h2, h1⟩
      · rw [ite_eq_right h0, Bool.and_eq_true] at h
        have h1 := UP_sound h.1
        have h2 := LOW_sound h.2
        rw [RN] at h1 h2
        exact ⟨h2.trans (P_mono zero_le_one (R_nonneg _) le_rfl ih.1),
          (P_mono zero_le_one (S_nonneg _) le_rfl ih.2).trans h1⟩

def dir (j c e : ℕ) : List (ℕ × ℕ) → ℕ → Bool
  | [], n => decide (n + 1 + j + 1 < 177) && decide (2 * hi (n+j+1) ≤ 2 * lo n + (c + e)) &&
      decide (2 * hi (n+1+j+1) ≤ 2 * lo (n+1) + (c + e))
  | (a,b) :: l, n => decide (j+n+1 < 177) && LOW (hi (j+n+1)) (lo j) (lo n) a b && dir j c e l (n+1)

def rowOK (r : ℕ × ℕ × ℕ × List (ℕ × ℕ)) : Bool :=
  match r with
  | (j, c, e, cs) => SH (lo j) c e && dir j c e cs (if j = 0 then 2 else j)

lemma rows_all : rows.all rowOK = true := by decide +kernel
lemma rows_cover : ∀ j < 86, j ≠ 1 → ∃ r ∈ rows, r.1 = j := by decide +kernel

lemma dir_sound {j c e : ℕ} (hs : SH (lo j) c e = true) : ∀ (l : List (ℕ × ℕ)) (n : ℕ),
    dir j c e l n = true → ∀ i, S (j+(n+i)+1) ≤ P (S j) (S (n+i))
  | [], n, h, i => by
      simp only [dir, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨h0, h1⟩, h2⟩ := h
      have hN := N_pos
      have cv : ∀ m, m + j + 1 < 177 → 2 * hi (m+j+1) ≤ 2 * lo m + (c + e) →
          S (m+j+1) - S m ≤ (R c + R e) / 2 := by
        intro m hm hh
        have a1 := (bounds _ hm).2
        have a2 := (bounds m (by omega)).1
        have : 2 * R (hi (m+j+1)) ≤ 2 * R (lo m) + (R c + R e) := by
          have h' : (2:ℝ) * hi (m+j+1) ≤ 2 * lo m + (c + e) := by exact_mod_cast hh
          have := div_le_div_of_nonneg_right h' hN.le
          refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_)) <;> unfold R <;> ring
        linarith
      have t := tail_step j n _ (cv n (by omega) h1) (cv (n+1) (by omega) h2) i
      have s := SH_sound (S_nonneg (n+i)) hs
      have m := P_mono (R_nonneg _) (S_nonneg (n+i)) (bounds j (by omega)).1 le_rfl
      rw [show j+(n+i)+1 = n+i+j+1 by ring]
      linarith
  | (a,b) :: l, n, h, i => by
      simp only [dir, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨h0, h1⟩, h2⟩ := h
      cases i with
      | zero =>
        have m := P_mono (R_nonneg _) (R_nonneg _) (bounds j (by omega)).1 (bounds n (by omega)).1
        exact ((bounds _ h0).2.trans (LOW_sound h1)).trans m
      | succ i =>
        have := dir_sound hs l (n+1) h2 i
        rwa [show n+1+i = n+(i+1) by ring] at this

lemma split_le {j n : ℕ} (hjn : j ≤ n) : S (j+n+1) ≤ P (S j) (S n) := by
  by_cases h1 : j = 1
  · subst h1; rw [show 1+n+1 = n+2 by ring]; exact le_rfl
  by_cases h2 : j < 86
  · obtain ⟨r, hr, hj⟩ := rows_cover j h2 h1
    have h := List.all_eq_true.1 rows_all r hr
    obtain ⟨j', c, e, cs⟩ := r
    simp only at hj; subst hj
    simp only [rowOK, Bool.and_eq_true] at h
    by_cases h0 : j' = 0
    · subst h0
      rcases n with _ | _ | n
      · simp [S, P00]
      · rw [P_symm]; exact le_rfl
      · have := dir_sound h.1 cs _ h.2 n
        rwa [ite_eq_left rfl, show 2 + n = n+1+1 by ring] at this
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hjn
      have := dir_sound h.1 cs _ h.2 i
      rwa [ite_eq_right h0] at this
  · push Not at h2
    have ck : hi 173 ≤ 2 * lo 86 ∧ hi 175 ≤ 2 * lo 87 ∧ hi 174 ≤ lo 86 + lo 87 ∧ hi 176 ≤ lo 87 + lo 88 := by
      decide +kernel
    have cv : ∀ x y z : ℕ, x ≤ y + z → R x ≤ R y + R z := by
      intro x y z h
      unfold R; rw [← add_div]
      exact div_le_div_of_nonneg_right (by exact_mod_cast h) N_pos.le
    have b := fun k (hk : k < 177) => bounds k hk
    have L := large_j 86
      (by have := cv _ _ _ (ck.1.trans_eq (two_mul _)); linarith [(b 173 (by omega)).2, (b 86 (by omega)).1])
      (by have := cv _ _ _ (ck.2.1.trans_eq (two_mul _)); linarith [(b 175 (by omega)).2, (b 87 (by omega)).1])
      (by have := cv _ _ _ ck.2.2.1; linarith [(b 174 (by omega)).2, (b 86 (by omega)).1, (b 87 (by omega)).1])
      (by have := cv _ _ _ ck.2.2.2; linarith [(b 176 (by omega)).2, (b 87 (by omega)).1, (b 88 (by omega)).1])
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h2
    obtain ⟨L1, L2⟩ := L i
    obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le hjn
    have t := tail_step (86+i) (86+i) (S (86+i))
      (by rw [show 86+i+(86+i)+1 = 2*(86+i)+1 by ring]; linarith)
      (by rw [show 86+i+1+(86+i)+1 = 2*(86+i)+2 by ring]; linarith) n'
    have := P_ge_add (S (86+i)) (S (86+i+n'))
    rw [show 86+i+(86+i+n')+1 = 86+i+n'+(86+i)+1 by ring]
    linarith

/-- the key inequality -/
theorem split_ineq (j n : ℕ) : S (j+n+1) ≤ P (S j) (S n) := by
  rcases le_total j n with h | h
  · exact split_le h
  · rw [P_symm, add_comm j n]; exact split_le h

/-! ### The limit -/

open Filter Topology

lemma g_strict : StrictMonoOn (fun u : ℝ => sinh (2*u) - 2*u) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) ?_
  intro x hx
  rw [interior_Ici] at hx
  have hd : HasDerivAt (fun u : ℝ => sinh (2*u) - 2*u) (cosh (2*x) * (2*1) - 2*1) x :=
    (((hasDerivAt_id x).const_mul 2).sinh).sub ((hasDerivAt_id x).const_mul 2)
  rw [hd.deriv]
  have : 1 < cosh (2*x) := one_lt_cosh.2 (by have : (0:ℝ) < x := hx; positivity)
  linarith

lemma ex_u : ∃ u : ℝ, 0 < u ∧ sinh (2*u) - 2*u = 1 := by
  have hc : ContinuousOn (fun u : ℝ => sinh (2*u) - 2*u) (Icc 0 1) := by fun_prop
  have h1 : (1:ℝ) ≤ sinh (2*1) - 2*1 := by
    have e2 : (7.38:ℝ) < exp 2 := by
      have := exp_one_gt_d9
      rw [show (2:ℝ) = 1 + 1 by norm_num, exp_add]; nlinarith
    have e3 : exp (-2:ℝ) < 1/7 := by
      rw [exp_neg, inv_eq_one_div]; exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
    rw [mul_one, sinh_eq]; linarith
  obtain ⟨u, hu, h⟩ := intermediate_value_Icc zero_le_one hc
    (show (1:ℝ) ∈ Icc _ _ from ⟨by simp, h1⟩)
  refine ⟨u, hu.1.lt_of_ne ?_, h⟩
  rintro rfl; simp at h

lemma D_ge {u : ℝ} (hu : 0 < u) (h : sinh (2*u) - 2*u = 1) (k : ℕ) : cosh u ≤ S (k+2) - S k := by
  have hs : sinh (2*u) = (exp u ^ 2 - exp (-u) ^ 2) / 2 := by
    rw [sinh_eq, pow_two, pow_two, ← exp_add, ← exp_add]; ring_nf
  have he : exp (-u) * exp u = 1 := by rw [← exp_add]; simp
  have := P_ge_shift (s := 1) (c := exp (-u)) (e := exp u) (S_nonneg k) (exp_pos _).le
    (exp_lt_exp.2 (by linarith)) (by rw [he]; norm_num) (by
      rw [he, ← exp_sub, log_exp]; linarith)
  rw [cosh_eq]; simp only [S]; linarith

lemma S_ge {u : ℝ} (hu : 0 < u) (h : sinh (2*u) - 2*u = 1) : ∀ k : ℕ, (k:ℝ) / 2 - 1 ≤ S k
  | 0 => by simp [S]
  | 1 => by simp [S]; norm_num
  | (k+2) => by
      have := S_ge hu h k
      have := D_ge hu h k
      have := one_le_cosh u
      push_cast; linarith

/-- quantitative upper bound on the increment -/
lemma D_le {u d t : ℝ} (hu : 0 < u) (h : sinh (2*u) - 2*u = 1) (ht : 0 ≤ t) (hd : 0 ≤ d)
    (hP : t + d ≤ P 1 t) (hm : 2 * exp u ≤ t + d) :
    2 * (d - cosh u) * (exp u - exp (-u)) ≤
      (d^2 + 2 * exp u^2) / (t + d) * (exp u - exp (-u)) := by
  have hep := exp_pos u
  have hen := exp_pos (-u)
  have hlt : exp (-u) < exp u := exp_lt_exp.2 (by linarith)
  set m := t + d with hmd
  have hm0 : 0 < m := by linarith
  have hs : sinh (2*u) = (exp u ^ 2 - exp (-u) ^ 2) / 2 := by
    rw [sinh_eq, pow_two, pow_two, ← exp_add, ← exp_add]; ring_nf
  have he : exp (-u) * exp u = 1 := by rw [← exp_add]; simp
  have hF : F (m^2) (1^2) (t^2) ≤ 1 := by
    have := F_mono (sq_nonneg m) (pow_le_pow_left₀ hm0.le hP 2) (sq_nonneg (1:ℝ)) (sq_nonneg t) le_rfl le_rfl
    rw [P_sq] at this
    exact this.trans_eq (G_ex (sq_nonneg _) (sq_nonneg _)).2
  set a := exp (-u) with ha
  set b := exp u with hb
  set K := (d^2 + 2*b^2)/m with hK
  have hbm : b / m ≤ 1 := (div_le_one hm0).2 (by linarith)
  have h1 := F_ge (g := m^2) (p := 1^2) (q := t^2) (a := a/m) (b := b/m) (sq_nonneg _) (sq_nonneg _)
    (sq_nonneg _) (by positivity) (by gcongr) hbm
  have hcv := intervalIntegral.mul_integral_comp_mul_left (a := a/m) (b := b/m)
    (f := fun y => 2*d - 1/y - y - K) m
  rw [mul_div_cancel₀ _ hm0.ne', mul_div_cancel₀ _ hm0.ne'] at hcv
  have hi0 : IntervalIntegrable (fun y : ℝ => 1/y) volume a b := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hlt.le]
    exact continuousOn_const.div continuousOn_id fun x hx => (hen.trans_le hx.1).ne'
  have hid : IntervalIntegrable (fun y : ℝ => y) volume a b := continuous_id.intervalIntegrable _ _
  have hi1 : IntervalIntegrable (fun y => 2*d - 1/y - y - K) volume a b :=
    ((intervalIntegrable_const.sub hi0).sub hid).sub intervalIntegrable_const
  have hval : ∫ y in a..b, (2*d - 1/y - y - K) = (2*d-K)*(b-a) - 2*u - (b^2-a^2)/2 := by
    rw [intervalIntegral.integral_sub ((intervalIntegrable_const.sub hi0).sub hid) intervalIntegrable_const,
      intervalIntegral.integral_sub (intervalIntegrable_const.sub hi0) hid,
      intervalIntegral.integral_sub intervalIntegrable_const hi0, integral_id,
      integral_one_div_of_pos hen hep]
    rw [ha, hb, ← exp_sub, log_exp]; simp; ring
  have hle : ∫ y in a..b, (2*d - 1/y - y - K) ≤ F (m^2) (1^2) (t^2) := by
    refine le_trans ?_ h1
    rw [← hcv, ← intervalIntegral.integral_const_mul]
    have hi2 : IntervalIntegrable (fun x => m * (2*d - 1/(m*x) - (m*x) - K)) volume (a/m) (b/m) := by
      refine IntervalIntegrable.const_mul ?_ _
      have := hi1.comp_mul_left (c := m)
      simpa [hm0.ne'] using this
    refine intervalIntegral.integral_mono_on (by gcongr) hi2
      (ph_int (sq_nonneg _) (sq_nonneg _) (sq_nonneg _) (by positivity) (by gcongr) hbm) ?_
    intro x hx
    refine le_max_of_le_left ?_
    have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx.1
    have hmx : m * x ≤ b := by have := hx.2; rw [le_div_iff₀ hm0] at this; linarith
    have hx2 : x ≤ 1/2 := by nlinarith
    have g1 : t^2/(1-x) ≤ t^2*(1+x+2*x^2) := by
      rw [div_le_iff₀ (by linarith), mul_assoc]
      refine le_mul_of_one_le_right (sq_nonneg t) ?_
      nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - 2*x by linarith)]
    have htm : t^2 ≤ m^2 := by apply pow_le_pow_left₀ ht; linarith
    have g2 : t^2*(1+x+2*x^2) ≤ t^2 + m^2*(x+2*x^2) := by nlinarith [mul_le_mul_of_nonneg_right htm (show 0 ≤ x+2*x^2 by positivity)]
    have g3 : m * K = d^2 + 2*b^2 := by rw [hK]; field_simp
    have g4 : m^2 - t^2 = 2*d*m - d^2 := by rw [hmd]; ring
    have g5 : m * (1/(m*x)) = 1^2/x := by field_simp
    have g6 : (m*x)^2 ≤ b^2 := pow_le_pow_left₀ (by positivity) hmx 2
    rw [mul_sub, mul_sub, mul_sub, g5, g3]
    nlinarith
  have hch : 2 * cosh u = a + b := by rw [cosh_eq]; ring
  have := hle.trans hF
  rw [hval] at this
  nlinarith

lemma tend_D {u : ℝ} (hu : 0 < u) (h : sinh (2*u) - 2*u = 1) :
    Tendsto (fun k => S (k+2) - S k) atTop (𝓝 (cosh u)) := by
  have hlt : 0 < exp u - exp (-u) := sub_pos.2 (exp_lt_exp.2 (by linarith))
  set M := S 2 - S 0 with hM
  have hST : Tendsto (fun k => S (k+2)) atTop atTop := by
    refine tendsto_atTop_mono (fun k => (S_ge hu h (k+2))) ?_
    refine tendsto_atTop_add_const_right _ _ (Tendsto.atTop_div_const two_pos ?_)
    exact (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 2)
  have hup : Tendsto (fun k => cosh u + (M^2 + 2*exp u^2)/2 / S (k+2)) atTop (𝓝 (cosh u + 0)) :=
    tendsto_const_nhds.add (hST.const_div_atTop _)
  rw [add_zero] at hup
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
    (Eventually.of_forall (D_ge hu h)) ?_
  filter_upwards [hST.eventually_ge_atTop (2*exp u)] with k hk
  have hd0 : 0 ≤ S (k+2) - S k := (one_pos.le.trans (one_le_cosh u)).trans (D_ge hu h k)
  have hdM : S (k+2) - S k ≤ M := D_anti (Nat.zero_le k)
  have := D_le (d := S (k+2) - S k) hu h (S_nonneg k) hd0 (by simp [S]) (by simpa using hk)
  rw [add_sub_cancel] at this
  have h2 := le_of_mul_le_mul_right this hlt
  have hSp : 0 < S (k+2) := lt_of_lt_of_le (by positivity) hk
  have h3 : ((S (k+2) - S k)^2 + 2*exp u^2)/S (k+2) ≤ (M^2 + 2*exp u^2)/S (k+2) := by gcongr
  have h4 : (M^2 + 2*exp u^2)/2/S (k+2) = (M^2 + 2*exp u^2)/S (k+2)/2 := by ring
  rw [h4]; linarith

lemma S_even (r : ℕ) : ∀ n, S (2*n+r) = S r + ∑ i ∈ Finset.range n, (S (2*i+r+2) - S (2*i+r))
  | 0 => by simp
  | n+1 => by
      rw [Finset.sum_range_succ, ← add_assoc, ← S_even r n, show 2*(n+1)+r = 2*n+r+2 by ring]; ring

lemma tend_S {u : ℝ} (hu : 0 < u) (h : sinh (2*u) - 2*u = 1) :
    Tendsto (fun k : ℕ => S k / k) atTop (𝓝 (cosh u / 2)) := by
  have key : ∀ r : ℕ, Tendsto (fun n : ℕ => S (2*n+r) / ((2*n+r : ℕ):ℝ)) atTop (𝓝 (cosh u / 2)) := by
    intro r
    have t1 : Tendsto (fun i => S (2*i+r+2) - S (2*i+r)) atTop (𝓝 (cosh u)) :=
      (tend_D hu h).comp (tendsto_atTop_mono (fun n => (by omega : n ≤ 2*n+r)) tendsto_id)
    have t2 := t1.cesaro
    have t3 : Tendsto (fun n : ℕ => S r / (n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have t4 : Tendsto (fun n : ℕ => (r:ℝ) / (n:ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have t5 := (t3.add t2).div (tendsto_const_nhds (x := (2:ℝ)) |>.add t4) (by norm_num)
    simp only [zero_add, add_zero] at t5
    refine t5.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    simp only [Pi.div_apply]
    rw [S_even r n]; push_cast; field_simp
  have k0 := key 0
  have k1 := key 1
  rw [tendsto_iff_forall_eventually_mem] at k0 k1 ⊢
  intro s hs
  obtain ⟨a, ha⟩ := eventually_atTop.1 (k0 s hs)
  obtain ⟨b, hb⟩ := eventually_atTop.1 (k1 s hs)
  refine eventually_atTop.2 ⟨2*a+2*b+1, fun k hk => ?_⟩
  rcases Nat.even_or_odd' k with ⟨c, rfl | rfl⟩
  · exact ha c (by omega)
  · exact hb c (by omega)

/-- the objective of the variational formula -/
noncomputable def obj (x : ℝ) : ℝ := (1 + x) * (1 - log x) / (8 * (1 - x))

lemma obj_min {u : ℝ} (hu : 0 < u) (h : sinh (2*u) - 2*u = 1) :
    IsLeast (obj '' Ioo 0 1) (cosh u ^ 2 / 4) := by
  have form : ∀ v : ℝ, 0 < v → obj (exp (-(2*v))) = (1 + 2*v) * cosh v / (8 * sinh v) := by
    intro v hv
    have hs : 0 < sinh v := sinh_pos_iff.2 hv
    have e1 : 1 + exp (-(2*v)) = 2 * exp (-v) * cosh v := by
      rw [cosh_eq]
      have : exp (-v) * exp v = 1 := by rw [← exp_add]; simp
      have e : exp (-(2*v)) = exp (-v) * exp (-v) := by rw [← exp_add]; ring_nf
      rw [e]; linear_combination -this
    have e2 : 1 - exp (-(2*v)) = 2 * exp (-v) * sinh v := by
      rw [sinh_eq]
      have : exp (-v) * exp v = 1 := by rw [← exp_add]; simp
      have e : exp (-(2*v)) = exp (-v) * exp (-v) := by rw [← exp_add]; ring_nf
      rw [e]; linear_combination -this
    unfold obj
    rw [log_exp, e1, e2]
    have := exp_pos (-v)
    field_simp; ring
  have hcs : ∀ v : ℝ, cosh v ^2 = 1 + sinh v ^2 := fun v => by rw [cosh_sq]; ring
  constructor
  · refine ⟨exp (-(2*u)), ⟨exp_pos _, by rw [← exp_zero]; exact exp_lt_exp.2 (by linarith)⟩, ?_⟩
    have hs : 0 < sinh u := sinh_pos_iff.2 hu
    rw [form u hu, show 1 + 2*u = sinh (2*u) by linarith, sinh_two_mul]
    field_simp; ring
  · rintro _ ⟨x, hx, rfl⟩
    have hv : 0 < -(log x)/2 := by have := log_neg hx.1 hx.2; linarith
    set v := -(log x)/2 with hvd
    have hxv : x = exp (-(2*v)) := by
      rw [hvd, show -(2*(-(log x)/2)) = log x by ring, exp_log hx.1]
    rw [hxv, form v hv]
    have hs : 0 < sinh v := sinh_pos_iff.2 hv
    have hcp := cosh_pos v
    let k : ℝ → ℝ := fun w => w - cosh u ^2 * (sinh w / cosh w)
    have hk : ∀ w, HasDerivAt k (1 - cosh u ^2 / cosh w ^2) w := by
      intro w
      have h1 := (((hasDerivAt_sinh w).div (hasDerivAt_cosh w) (cosh_pos w).ne').const_mul (cosh u ^2))
      have h2 := (hasDerivAt_id w).sub h1
      have e : cosh w * cosh w - sinh w * sinh w = 1 := by linear_combination hcs w
      rw [e, mul_one_div] at h2
      exact h2
    have hkc : Continuous k := continuous_iff_continuousAt.2 fun w => (hk w).continuousAt
    have hmin : k u ≤ k v := by
      rcases le_total u v with huv | huv
      · refine monotoneOn_of_deriv_nonneg (convex_Ici u) hkc.continuousOn
          (fun w _ => (hk w).differentiableAt.differentiableWithinAt) ?_ self_mem_Ici huv huv
        intro w hw
        rw [interior_Ici] at hw
        have hw' : u < w := hw
        rw [(hk w).deriv, sub_nonneg, div_le_one (pow_pos (cosh_pos w) 2)]
        exact pow_le_pow_left₀ (cosh_pos u).le
          (cosh_le_cosh.2 (by rw [abs_of_pos hu, abs_of_pos (hu.trans hw')]; exact hw'.le)) 2
      · refine antitoneOn_of_deriv_nonpos (convex_Icc 0 u) hkc.continuousOn
          (fun w _ => (hk w).differentiableAt.differentiableWithinAt) ?_ ⟨hv.le, huv⟩ ⟨hu.le, le_rfl⟩ huv
        intro w hw
        rw [interior_Icc] at hw
        rw [(hk w).deriv, sub_nonpos, one_le_div (pow_pos (cosh_pos w) 2)]
        exact pow_le_pow_left₀ (cosh_pos w).le
          (cosh_le_cosh.2 (by rw [abs_of_pos hu, abs_of_pos hw.1]; exact hw.2.le)) 2
    have hku : cosh u ^2 * (sinh u / cosh u) = sinh (2*u) / 2 := by
      have := (cosh_pos u).ne'
      rw [sinh_two_mul]; field_simp
    have h3 : 2 * cosh u ^2 * (sinh v / cosh v) ≤ 1 + 2*v := by
      simp only [k] at hmin
      rw [hku] at hmin; linarith
    rw [← mul_div_assoc, div_le_iff₀ hcp] at h3
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith

/-- numerical value of the constant -/
lemma obj_num {u : ℝ} (hu : 0 < u) (h : sinh (2*u) - 2*u = 1) :
    0.4883 < cosh u ^ 2 / 4 ∧ cosh u ^ 2 / 4 < 0.48835 := by
  have hF := g_strict
  have up : ∀ x : ℝ, 0 ≤ x → x ≤ 1 → exp x ≤ (∑ m ∈ Finset.range 10, x ^ m / m.factorial) +
      x ^ 10 * (10 + 1) / ((10:ℕ).factorial * 10) := fun x h0 h1 => by
    have := Real.exp_bound' h0 h1 (n := 10) (by norm_num); exact_mod_cast this
  have dn : ∀ x : ℝ, 0 ≤ x → (∑ m ∈ Finset.range 10, x ^ m / m.factorial) ≤ exp x :=
    fun x h0 => Real.sum_le_exp_of_nonneg h0 10
  have sq : ∀ x : ℝ, sinh (2*x) = (exp x ^2 - 1/exp x ^2)/2 := fun x => by
    rw [sinh_eq, exp_neg, show 2*x = x + x by ring, exp_add]; ring
  have l1 : (0.86451:ℝ) < u := by
    refine (hF.lt_iff_lt (show (0.86451:ℝ) ∈ Ici 0 by norm_num [mem_Ici]) hu.le).1 ?_
    show sinh (2*0.86451) - 2*0.86451 < sinh (2*u) - 2*u
    rw [h, sq]
    have h1 := up 0.86451 (by norm_num) (by norm_num)
    have h1' : exp (0.86451:ℝ) ≤ 2.37385 := h1.trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
    have h2 : exp (0.86451:ℝ)^2 ≤ 2.37385^2 := pow_le_pow_left₀ (exp_pos _).le h1' 2
    have h3 : 1/(2.37385:ℝ)^2 ≤ 1/exp (0.86451:ℝ)^2 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at h2 h3 ⊢; linarith
  have l2 : u < (0.86462:ℝ) := by
    refine (hF.lt_iff_lt hu.le (show (0.86462:ℝ) ∈ Ici 0 by norm_num [mem_Ici])).1 ?_
    show sinh (2*u) - 2*u < sinh (2*0.86462) - 2*0.86462
    rw [h, sq]
    have h1 := dn 0.86462 (by norm_num)
    have h1' : (2.374100:ℝ) ≤ exp (0.86462:ℝ) := le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial]) h1
    have h2 : (2.374100:ℝ)^2 ≤ exp (0.86462:ℝ)^2 := pow_le_pow_left₀ (by norm_num) h1' 2
    have h3 : 1/exp (0.86462:ℝ)^2 ≤ 1/(2.374100:ℝ)^2 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at h2 h3 ⊢; linarith
  have e1 : cosh (2*u) = 2*cosh u^2 - 1 := by rw [cosh_two_mul, sinh_sq]; ring
  have e2 : cosh (2*u)^2 = 1 + (1+2*u)^2 := by
    rw [cosh_sq, show sinh (2*u) = 1+2*u by linarith]; ring
  have e3 := cosh_pos (2*u)
  have e4 : (1+2*(0.86451:ℝ))^2 < (1+2*u)^2 := pow_lt_pow_left₀ (by linarith) (by norm_num) two_ne_zero
  have e5 : (1+2*u)^2 < (1+2*(0.86462:ℝ))^2 := pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
  constructor
  · have : (2.9064:ℝ) < cosh (2*u) := by
      refine lt_of_pow_lt_pow_left₀ 2 e3.le ?_
      rw [e2]; norm_num at e4 ⊢; linarith
    linarith
  · have : cosh (2*u) < (2.9068:ℝ) := by
      refine lt_of_pow_lt_pow_left₀ 2 (by norm_num) ?_
      rw [e2]; norm_num at e5 ⊢; linarith
    linarith


/-! ### Patterns: the Bellman value on lists and its minimum -/

/-- the value `β` given by the Bellman recursion, for a word of distinct numbers -/
noncomputable def bval : List ℕ → ℝ
  | [] => 0
  | a :: t => G (bval (t.filter (· < a))) (bval (t.filter (a < ·)))
termination_by l => l.length
decreasing_by
  all_goals
    simp only [List.length_unattach, List.length_cons]
    exact Nat.lt_succ_of_le ((List.length_filter_le _ _).trans (by simp))

lemma bval_nil : bval [] = 0 := by rw [bval]
lemma bval_cons (a : ℕ) (t : List ℕ) :
    bval (a :: t) = G (bval (t.filter (· < a))) (bval (t.filter (a < ·))) := by rw [bval]

lemma bval_nonneg : ∀ (n : ℕ) (l : List ℕ), l.length ≤ n → 0 ≤ bval l
  | _, [], _ => by rw [bval_nil]
  | 0, a :: t, h => by simp at h
  | n+1, a :: t, h => by
      rw [bval_cons]
      have h' : t.length ≤ n := by simpa using h
      exact (G_ex (bval_nonneg n _ ((List.length_filter_le _ _).trans h'))
        (bval_nonneg n _ ((List.length_filter_le _ _).trans h'))).1.le

lemma bval_nn (l : List ℕ) : 0 ≤ bval l := bval_nonneg _ l le_rfl

lemma filter_len {a : ℕ} : ∀ t : List ℕ, a ∉ t →
    (t.filter (· < a)).length + (t.filter (a < ·)).length = t.length
  | [], _ => rfl
  | b :: t, h => by
      have hb : a ≠ b ∧ a ∉ t := by simpa using h
      have ih := filter_len t hb.2
      rcases lt_or_gt_of_ne hb.1 with h1 | h1
      · simp [h1, h1.not_gt]; omega
      · simp [h1, h1.not_gt]; omega

lemma S_sq_le_bval : ∀ (n : ℕ) (l : List ℕ), l.length = n → l.Nodup → S n ^ 2 ≤ bval l := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro l hl hd
    match l, hl, hd with
    | [], hl, _ => simp at hl; subst hl; simp [S, bval_nil]
    | a :: t, hl, hd =>
      have hd' := List.nodup_cons.1 hd
      have hlen := filter_len t hd'.1
      simp only [List.length_cons] at hl
      have h1 := ih _ (by omega) (t.filter (· < a)) rfl (hd'.2.filter _)
      have h2 := ih _ (by omega) (t.filter (a < ·)) rfl (hd'.2.filter _)
      rw [bval_cons]
      refine le_trans ?_ (G_mono (sq_nonneg _) (sq_nonneg _) h1 h2)
      rw [← P_sq, ← hl, ← hlen]
      exact pow_le_pow_left₀ (S_nonneg _) (split_ineq _ _) 2

/-! ### Potential of a partial embedding -/

section Potential
variable (k : ℕ) (a : ℕ → ℕ)

/-- remaining word after `j` selections -/
def rem (j : ℕ) : List ℕ := (List.range' j (k - j)).map a
/-- selected values, together with `0` -/
def sel (j : ℕ) : Finset ℕ := insert 0 ((Finset.range j).image a)
/-- selected values, together with `0` and `k+1` -/
def bd (j : ℕ) : Finset ℕ := insert (k+1) (sel a j)
/-- next element of `bd` -/
noncomputable def nx (j v : ℕ) : ℕ := sInf {w | v < w ∧ w ∈ bd k a j}
/-- the remaining word inside the gap above `v` -/
noncomputable def gapw (j v : ℕ) : List ℕ := (rem k a j).filter (fun x => v < x ∧ x < nx k a j v)
/-- potential: expected remaining time under optimal play -/
noncomputable def V (j : ℕ) (ξ : ℕ → ℝ) : ℝ :=
  ∑ v ∈ sel a j, bval (gapw k a j v) / (ξ (nx k a j v) - ξ v)
/-- `ξ` is a valid partial embedding of the first `j` letters -/
def Valid (j : ℕ) (ξ : ℕ → ℝ) : Prop :=
  ξ 0 = 0 ∧ ξ (k+1) = 1 ∧ ∀ v ∈ bd k a j, ∀ w ∈ bd k a j, v < w → ξ v < ξ w

variable {k a}

lemma nx_spec {j v : ℕ} (hv : v < k+1) : v < nx k a j v ∧ nx k a j v ∈ bd k a j :=
  Nat.sInf_mem (s := {w | v < w ∧ w ∈ bd k a j}) ⟨k+1, hv, Finset.mem_insert_self _ _⟩

lemma nx_le {j v w : ℕ} (h : v < w) (hw : w ∈ bd k a j) : nx k a j v ≤ w := Nat.sInf_le ⟨h, hw⟩

lemma nx_eq {j v w : ℕ} (h : v < w) (hw : w ∈ bd k a j) (hm : ∀ x ∈ bd k a j, v < x → w ≤ x) :
    nx k a j v = w :=
  le_antisymm (nx_le h hw) (hm _ (Nat.sInf_mem (s := {w | v < w ∧ w ∈ bd k a j}) ⟨w, h, hw⟩).2
    (Nat.sInf_mem (s := {w | v < w ∧ w ∈ bd k a j}) ⟨w, h, hw⟩).1)

/-- the word `a 0, …, a (k-1)` is an injective word in `1, …, k` -/
structure Word (k : ℕ) (a : ℕ → ℕ) : Prop where
  pos : ∀ i < k, 0 < a i
  le : ∀ i < k, a i ≤ k
  inj : ∀ i < k, ∀ j < k, a i = a j → i = j

lemma sel_lt (h : Word k a) {j v : ℕ} (hj : j ≤ k) (hv : v ∈ sel a j) : v < k+1 := by
  simp only [sel, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hv
  rcases hv with rfl | ⟨i, hi, rfl⟩
  · omega
  · have := h.le i (by omega); omega

lemma rem_succ {j : ℕ} (hj : j < k) : rem k a j = a j :: rem k a (j+1) := by
  unfold rem
  rw [show k - j = (k - (j+1)) + 1 by omega, List.range'_succ]; simp

lemma mem_rem {j x : ℕ} : x ∈ rem k a j ↔ ∃ i, j ≤ i ∧ i < k ∧ a i = x := by
  simp only [rem, List.mem_map, List.mem_range'_1]
  constructor
  · rintro ⟨i, hi, rfl⟩; exact ⟨i, hi.1, by omega, rfl⟩
  · rintro ⟨i, h1, h2, rfl⟩; exact ⟨i, by omega, rfl⟩

lemma sel_succ (j : ℕ) : sel a (j+1) = insert (a j) (sel a j) := by
  unfold sel; rw [Finset.range_add_one, Finset.image_insert, Finset.insert_comm]

lemma bd_succ (j : ℕ) : bd k a (j+1) = insert (a j) (bd k a j) := by
  unfold bd; rw [sel_succ, Finset.insert_comm]

lemma notMem_bd (h : Word k a) {j : ℕ} (hj : j < k) : a j ∉ bd k a j := by
  simp only [bd, sel, Finset.mem_insert, Finset.mem_image, Finset.mem_range, not_or, not_exists, not_and]
  have := h.pos j hj
  have := h.le j hj
  refine ⟨by omega, by omega, fun i hi he => ?_⟩
  have := h.inj i (by omega) j hj he
  omega

lemma V_nonneg (h : Word k a) {j : ℕ} (hj : j ≤ k) {ξ : ℕ → ℝ} (hξ : Valid k a j ξ) : 0 ≤ V k a j ξ := by
  refine Finset.sum_nonneg fun v hv => div_nonneg (bval_nn _) ?_
  have hs := nx_spec (a := a) (j := j) (sel_lt h hj hv)
  exact (sub_pos.2 (hξ.2.2 v (Finset.mem_insert_of_mem hv) _ hs.2 hs.1)).le

lemma V_last (ξ : ℕ → ℝ) : V k a k ξ = 0 := by
  simp [V, gapw, rem, bval_nil]

lemma V_zero (h : Word k a) {ξ : ℕ → ℝ} (hξ : Valid k a 0 ξ) : V k a 0 ξ = bval (rem k a 0) := by
  have hn : nx k a 0 0 = k+1 := by
    refine nx_eq (by omega) (Finset.mem_insert_self _ _) ?_
    intro x hx h0
    simp [bd, sel] at hx; omega
  have hg : gapw k a 0 0 = rem k a 0 := by
    unfold gapw; rw [hn, List.filter_eq_self]
    intro x hx
    obtain ⟨i, _, hi, rfl⟩ := mem_rem.1 hx
    have := h.pos i hi; have := h.le i hi
    simp; omega
  have : sel a 0 = {0} := by simp [sel]
  rw [V, this, Finset.sum_singleton, hn, hg, hξ.1, hξ.2.1]; simp

/-- one selection splits exactly one gap -/
lemma V_step (h : Word k a) {j : ℕ} (hj : j < k) : ∃ v0 ∈ bd k a j, ∃ w0 ∈ bd k a j, ∃ p q : ℝ,
    0 ≤ p ∧ 0 ≤ q ∧ v0 < w0 ∧ ∀ ξ : ℕ → ℝ, Valid k a j ξ → ∀ z : ℝ,
      (Valid k a (j+1) (Function.update ξ (a j) z) ↔ ξ v0 < z ∧ z < ξ w0) ∧
      V k a j ξ - V k a (j+1) (Function.update ξ (a j) z) =
        G p q / (ξ w0 - ξ v0) - p / (z - ξ v0) - q / (ξ w0 - z) := by
  classical
  have hA0 := h.pos j hj
  have hAk := h.le j hj
  have hnA := notMem_bd h hj
  set A := a j with hA
  have hne : ((sel a j).filter (· < A)).Nonempty := ⟨0, by simp [sel, hA0]⟩
  obtain ⟨v0, hv0m, hv0max⟩ := ((sel a j).filter (· < A)).exists_max_image id hne
  simp only [Finset.mem_filter, id] at hv0m hv0max
  obtain ⟨hv0, hv0A⟩ := hv0m
  have hv0b : v0 ∈ bd k a j := Finset.mem_insert_of_mem hv0
  set w0 := nx k a j v0 with hw0
  have hws := nx_spec (k := k) (a := a) (j := j) (v := v0) (by omega)
  rw [← hw0] at hws
  -- every boundary point is `≤ v0` or `≥ w0`
  have hdich : ∀ x ∈ bd k a j, x ≤ v0 ∨ w0 ≤ x := by
    intro x hx
    by_cases hc : v0 < x
    · exact Or.inr (nx_le hc hx)
    · exact Or.inl (not_lt.1 hc)
  have hAw : A < w0 := by
    by_contra hc
    have hne : w0 ≠ A := fun e => hnA (e ▸ hws.2)
    have hlt : w0 < A := lt_of_le_of_ne (not_lt.1 hc) hne
    have : w0 ∈ sel a j := by
      rcases Finset.mem_insert.1 hws.2 with e | e
      · omega
      · exact e
    have := hv0max w0 ⟨this, hlt⟩
    omega
  have hAsel : A ∉ sel a j := fun e => hnA (Finset.mem_insert_of_mem e)
  -- next elements at stage `j+1`
  have n1 : nx k a (j+1) v0 = A := by
    refine nx_eq hv0A (by rw [bd_succ]; exact Finset.mem_insert_self _ _) ?_
    intro x hx hlt
    rw [bd_succ, Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact le_rfl
    · rcases hdich x hx with h1 | h1 <;> omega
  have n2 : nx k a (j+1) A = w0 := by
    refine nx_eq hAw (by rw [bd_succ]; exact Finset.mem_insert_of_mem hws.2) ?_
    intro x hx hlt
    rw [bd_succ, Finset.mem_insert, ← hA] at hx
    rcases hx with rfl | hx
    · omega
    · rcases hdich x hx with h1 | h1 <;> omega
  have n3 : ∀ v ∈ sel a j, v ≠ v0 → nx k a (j+1) v = nx k a j v := by
    intro v hv hne
    have hs := nx_spec (k := k) (a := a) (j := j) (v := v) (sel_lt h hj.le hv)
    refine nx_eq hs.1 (by rw [bd_succ]; exact Finset.mem_insert_of_mem hs.2) ?_
    intro x hx hlt
    rw [bd_succ, Finset.mem_insert, ← hA] at hx
    rcases hx with rfl | hx
    · rcases hdich v (Finset.mem_insert_of_mem hv) with h1 | h1
      · have := nx_le (k := k) (a := a) (j := j) (lt_of_le_of_ne h1 hne) hv0b
        omega
      · omega
    · exact nx_le hlt hx
  -- words in the gaps
  have g3 : ∀ v ∈ sel a j, v ≠ v0 → gapw k a (j+1) v = gapw k a j v := by
    intro v hv hne
    unfold gapw
    rw [n3 v hv hne, rem_succ hj, List.filter_cons, ite_eq_right]
    simp only [decide_eq_true_eq, not_and, not_lt, ← hA]
    intro hlt
    rcases hdich v (Finset.mem_insert_of_mem hv) with h1 | h1
    · have := nx_le (k := k) (a := a) (j := j) (lt_of_le_of_ne h1 hne) hv0b
      omega
    · omega
  have g0 : gapw k a j v0 = A :: (rem k a (j+1)).filter (fun x => v0 < x ∧ x < w0) := by
    unfold gapw
    rw [rem_succ hj, List.filter_cons, ite_eq_left]
    simp only [decide_eq_true_eq]; exact ⟨hv0A, hAw⟩
  have g1 : gapw k a (j+1) v0 =
      ((rem k a (j+1)).filter (fun x => v0 < x ∧ x < w0)).filter (· < A) := by
    unfold gapw
    rw [n1, List.filter_filter]
    refine List.filter_congr fun x _ => ?_
    rw [← Bool.decide_and]; exact decide_eq_decide.2 (by omega)
  have g2 : gapw k a (j+1) A =
      ((rem k a (j+1)).filter (fun x => v0 < x ∧ x < w0)).filter (A < ·) := by
    unfold gapw
    rw [n2, List.filter_filter]
    refine List.filter_congr fun x _ => ?_
    rw [← Bool.decide_and]; exact decide_eq_decide.2 (by omega)
  refine ⟨v0, hv0b, w0, hws.2, bval (gapw k a (j+1) v0), bval (gapw k a (j+1) A), bval_nn _, bval_nn _,
    hws.1, ?_⟩
  intro ξ hξ z
  set ξ' := Function.update ξ A z with hξ'
  have uA : ξ' A = z := Function.update_self _ _ _
  have uo : ∀ x, x ≠ A → ξ' x = ξ x := fun x hx => Function.update_of_ne hx _ _
  have ub : ∀ x ∈ bd k a j, ξ' x = ξ x := fun x hx => uo x fun e => hnA (e ▸ hx)
  constructor
  · constructor
    · intro hv
      have m1 : A ∈ bd k a (j+1) := by rw [bd_succ]; exact Finset.mem_insert_self _ _
      have m2 : ∀ x ∈ bd k a j, x ∈ bd k a (j+1) := fun x hx => by
        rw [bd_succ]; exact Finset.mem_insert_of_mem hx
      have h1 := hv.2.2 v0 (m2 _ hv0b) A m1 hv0A
      have h2 := hv.2.2 A m1 w0 (m2 _ hws.2) hAw
      rw [uA, ub _ hv0b] at h1
      rw [uA, ub _ hws.2] at h2
      exact ⟨h1, h2⟩
    · rintro ⟨hz1, hz2⟩
      have mono : ∀ x ∈ bd k a j, ∀ y ∈ bd k a j, x ≤ y → ξ x ≤ ξ y := by
        intro x hx y hy hxy
        rcases hxy.eq_or_lt with rfl | hlt
        · exact le_rfl
        · exact (hξ.2.2 x hx y hy hlt).le
      refine ⟨by rw [uo 0 (by omega)]; exact hξ.1, by rw [uo _ (by omega)]; exact hξ.2.1, ?_⟩
      intro x hx y hy hxy
      rw [bd_succ, Finset.mem_insert, ← hA] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · omega
      · rw [uA, ub y hy]
        rcases hdich y hy with h1 | h1
        · omega
        · exact hz2.trans_le (mono _ hws.2 _ hy h1)
      · rw [uA, ub x hx]
        rcases hdich x hx with h1 | h1
        · exact (mono _ hx _ hv0b h1).trans_lt hz1
        · omega
      · rw [ub x hx, ub y hy]; exact hξ.2.2 x hx y hy hxy
  · have e1 : V k a (j+1) ξ' = bval (gapw k a (j+1) A) / (ξ w0 - z) +
        (bval (gapw k a (j+1) v0) / (z - ξ v0) +
          ∑ v ∈ (sel a j).erase v0, bval (gapw k a j v) / (ξ (nx k a j v) - ξ v)) := by
      rw [V, sel_succ, Finset.sum_insert hAsel, n2, uA, ub _ hws.2,
        ← Finset.add_sum_erase _ _ hv0, n1, uA, ub _ hv0b]
      congr 2
      refine Finset.sum_congr rfl fun v hv => ?_
      have hv' := Finset.mem_erase.1 hv
      have hs := nx_spec (k := k) (a := a) (j := j) (v := v) (sel_lt h hj.le hv'.2)
      rw [n3 v hv'.2 hv'.1, g3 v hv'.2 hv'.1, ub _ hs.2, ub _ (Finset.mem_insert_of_mem hv'.2)]
    have e2 : V k a j ξ = G (bval (gapw k a (j+1) v0)) (bval (gapw k a (j+1) A)) / (ξ w0 - ξ v0) +
          ∑ v ∈ (sel a j).erase v0, bval (gapw k a j v) / (ξ (nx k a j v) - ξ v) := by
      rw [V, ← Finset.add_sum_erase _ _ hv0, g0, bval_cons, ← g1, ← g2]
    rw [e1, e2]; ring

lemma V_meas (j : ℕ) : Measurable (V k a j) := by
  unfold V
  refine Finset.measurable_sum _ fun v _ => ?_
  show Measurable fun ξ : ℕ → ℝ => bval (gapw k a j v) / (ξ (nx k a j v) - ξ v)
  fun_prop

lemma Valid_meas (j : ℕ) : MeasurableSet {ξ : ℕ → ℝ | Valid k a j ξ} := by
  have e : ∀ v : ℕ, Measurable (fun ξ : ℕ → ℝ => ξ v) := fun v => measurable_pi_apply v
  unfold Valid
  simp only [ofPred_and, ofPred_forall]
  refine (measurableSet_eq_fun (e 0) measurable_const).inter
    ((measurableSet_eq_fun (e (k+1)) measurable_const).inter ?_)
  refine Finset.measurableSet_biInter _ fun v _ => Finset.measurableSet_biInter _ fun w _ =>
    MeasurableSet.iInter fun _ => measurableSet_lt (e v) (e w)

end Potential


/-! ### The probabilistic model and the statement -/

open ProbabilityTheory
open scoped ENNReal

/-- The uniform law on `[0,1]`. -/
noncomputable def unif : Measure ℝ := volume.restrict (Icc 0 1)

instance : IsProbabilityMeasure unif := ⟨by simp [unif]⟩

/-- The law of an i.i.d. stream of uniform random numbers. A sample `ω` is the stream; the number
read at time `t = 1, 2, 3, …` is `ω (t - 1)`. -/
noncomputable def streamLaw : Measure (ℕ → ℝ) := Measure.infinitePi fun _ => unif

instance : IsProbabilityMeasure streamLaw := by unfold streamLaw; infer_instance

/-- The information available at time `t`: the first `t` numbers `ω 0, …, ω (t-1)` of the stream. -/
def history : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → ℝ)) where
  seq t := MeasurableSpace.comap (fun (ω : ℕ → ℝ) (i : Fin t) => ω i) inferInstance
  mono' := by
    intro s t hst
    have : (fun (ω : ℕ → ℝ) (i : Fin s) => ω i) =
        (fun (x : Fin t → ℝ) (i : Fin s) => x (Fin.castLE hst i)) ∘ (fun (ω : ℕ → ℝ) (i : Fin t) => ω i) := rfl
    show MeasurableSpace.comap _ _ ≤ MeasurableSpace.comap _ _
    rw [this, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (Measurable.comap_le (by fun_prop))
  le' := fun t => Measurable.comap_le (by fun_prop)

/-- An online embedding algorithm for the permutation `σ` of `k` letters: stopping times
`τ 0 < τ 1 < ⋯` (the times at which numbers are irrevocably selected; the decision at time `t` depends only
on the numbers read up to time `t`) such that almost surely the selected numbers exist and form a sequence
order-isomorphic to `σ`. -/
structure OnlineEmbedding {k : ℕ} (σ : Equiv.Perm (Fin k)) where
  /-- the selection times -/
  τ : Fin k → (ℕ → ℝ) → WithTop ℕ
  stopping : ∀ i, IsStoppingTime history (τ i)
  embeds : ∀ᵐ ω ∂streamLaw, ∃ t : Fin k → ℕ, (∀ i, τ i ω = (t i : WithTop ℕ)) ∧ (∀ i, 1 ≤ t i) ∧
    StrictMono t ∧ ∀ i j, ω (t i - 1) < ω (t j - 1) ↔ σ i < σ j

/-- The expected run-time (time of the last selection) of an online embedding algorithm. -/
noncomputable def OnlineEmbedding.expectedTime {k : ℕ} {σ : Equiv.Perm (Fin k)}
    (A : OnlineEmbedding σ) : ℝ≥0∞ :=
  ∫⁻ ω, ⨆ i, ENat.toENNReal (A.τ i ω) ∂streamLaw

/-- `β(σ)`: the least expected time in which an online algorithm embeds `σ`. -/
noncomputable def beta {k : ℕ} (σ : Equiv.Perm (Fin k)) : ℝ≥0∞ :=
  ⨅ A : OnlineEmbedding σ, A.expectedTime

/-- The map exchanging `0 ↔ 1`, `2 ↔ 3`, … on `Fin k`; if `k` is odd the last point is fixed. -/
def altFun (k : ℕ) (i : Fin k) : Fin k :=
  if i.1 % 2 = 0 then (if h : i.1 + 1 < k then ⟨i.1 + 1, h⟩ else i)
  else ⟨i.1 - 1, lt_of_le_of_lt (Nat.sub_le _ _) i.2⟩

lemma altFun_invol (k : ℕ) : Function.Involutive (altFun k) := by
  intro i
  apply Fin.ext
  unfold altFun
  split_ifs <;> simp_all <;> omega

/-- The alternating increasing permutation: `(2,1,4,3,…,2m,2m-1)` for `k = 2m` and
`(2,1,4,3,…,2m,2m-1,2m+1)` for `k = 2m+1` (written with values `0,…,k-1` instead of `1,…,k`). -/
def alt (k : ℕ) : Equiv.Perm (Fin k) := (altFun_invol k).toPerm

/-- Conjecture 1.10 of D. J. Altschuler, Q. Dubroff, K. Tikhomirov, *Online Permutation Embedding: Optimal
Stopping and Scaling Laws*, arXiv:2608.19050.
(1) `c_alt = lim β(Alt_n)/n²` exists and equals `min_{0<x<1} (1+x)(1-log x)/(8(1-x)) ≈ .4883`;
(2) `c_- = lim_k min_{σ ∈ Π_k} β(σ)/k²` is equal to `c_alt`;
(3) for every `k`, `Alt_k` minimises `β` over all permutations of `k` letters. -/
def Statement : Prop :=
  ∃ c : ℝ,
    (IsLeast ((fun x : ℝ => (1 + x) * (1 - Real.log x) / (8 * (1 - x))) '' Set.Ioo 0 1) c ∧
      |c - 0.4883| < 0.00005 ∧
      Filter.Tendsto (fun n : ℕ => beta (alt n) / (n : ℝ≥0∞) ^ 2) Filter.atTop (nhds (ENNReal.ofReal c))) ∧
    Filter.Tendsto (fun k : ℕ => (⨅ σ : Equiv.Perm (Fin k), beta σ) / (k : ℝ≥0∞) ^ 2) Filter.atTop
      (nhds (ENNReal.ofReal c)) ∧
    ∀ (k : ℕ) (σ : Equiv.Perm (Fin k)), beta (alt k) ≤ beta σ


/-! ### One step of the potential, integrated over the next number -/

section Step
variable {k : ℕ} {a : ℕ → ℕ}

lemma gap_integral {l r p q : ℝ} (hl : 0 ≤ l) (hr : r ≤ 1) (hlr : l < r) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∫⁻ z, (if l < z ∧ z < r then
      ENNReal.ofReal (G p q / (r - l) - p / (z - l) - q / (r - z)) else 0) ∂unif = 1 := by
  have hw : 0 < r - l := sub_pos.2 hlr
  obtain ⟨hG0, hG1⟩ := G_ex hp hq
  let f : ℝ → ℝ := fun z => (r-l)⁻¹ * ph (G p q) p q ((r-l)⁻¹ * z + (-(r-l)⁻¹ * l))
  have hfi : IntervalIntegrable f volume l r := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hlr.le]
    refine Measure.integrableOn_of_bounded (M := (r-l)⁻¹ * G p q) (by simp)
      (((ph_meas _ _ _).comp (by fun_prop)).const_mul _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have e : (r-l)⁻¹ * x + (-(r-l)⁻¹ * l) = (x - l)/(r-l) := by ring
    rw [Real.norm_of_nonneg (mul_nonneg (inv_pos.2 hw).le (ph_nonneg _ _ _ _))]
    refine mul_le_mul_of_nonneg_left (ph_le hG0.le hp hq ?_ ?_) (inv_pos.2 hw).le
    · rw [e]; exact div_nonneg (by linarith [hx.1]) hw.le
    · rw [e, div_le_one hw]; linarith [hx.2]
  have hval : ∫ z in l..r, f z = 1 := by
    simp only [f]
    rw [intervalIntegral.integral_const_mul]
    have := intervalIntegral.mul_integral_comp_mul_add (a := l) (b := r)
      (f := ph (G p q) p q) (r-l)⁻¹ (-(r-l)⁻¹ * l)
    rw [this, show (r-l)⁻¹ * l + -(r-l)⁻¹ * l = 0 by ring,
      show (r-l)⁻¹ * r + -(r-l)⁻¹ * l = 1 by field_simp; ring]
    exact hG1
  have step : ∀ z, (if l < z ∧ z < r then
      ENNReal.ofReal (G p q / (r - l) - p / (z - l) - q / (r - z)) else 0) =
      (Ioo l r).indicator (fun z => ENNReal.ofReal (f z)) z := by
    intro z
    by_cases h : l < z ∧ z < r
    · rw [ite_eq_left h, indicator_of_mem (show z ∈ Ioo l r from h)]
      have h1 := sub_pos.2 h.1
      have h2 := sub_pos.2 h.2
      simp only [f, ph]
      rw [mul_max_of_nonneg _ _ (inv_pos.2 hw).le, mul_zero, ENNReal.ofReal_max, ENNReal.ofReal_zero,
        max_eq_left zero_le]
      congr 1
      have e : (r-l)⁻¹ * z + (-(r-l)⁻¹ * l) = (z - l)/(r-l) := by ring
      have e2 : 1 - (z - l)/(r-l) = (r - z)/(r-l) := by field_simp; ring
      rw [e, e2]; field_simp
    · rw [ite_eq_right h, indicator_of_notMem (show z ∉ Ioo l r from h)]
  simp_rw [step]
  rw [lintegral_indicator measurableSet_Ioo, unif, Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_left.2 (show Ioo l r ⊆ Icc 0 1 from fun x hx => ⟨hl.trans hx.1.le, hx.2.le.trans hr⟩),
    restrict_Ioo_eq_restrict_Ioc]
  rw [← ofReal_integral_eq_lintegral_ofReal, ← intervalIntegral.integral_of_le hlr.le, hval, ENNReal.ofReal_one]
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hlr.le).1 hfi
  · exact Filter.Eventually.of_forall fun z => mul_nonneg (inv_pos.2 hw).le (ph_nonneg _ _ _ _)

variable (k a) in
open Classical in
/-- positive part of the decrease of the potential if the number `z` is selected -/
noncomputable def gain (j : ℕ) (ξ : ℕ → ℝ) (z : ℝ) : ℝ≥0∞ :=
  if Valid k a (j+1) (Function.update ξ (a j) z) then
    ENNReal.ofReal (V k a j ξ - V k a (j+1) (Function.update ξ (a j) z)) else 0

lemma gain_int (h : Word k a) {j : ℕ} (hj : j < k) {ξ : ℕ → ℝ} (hξ : Valid k a j ξ) :
    ∫⁻ z, gain k a j ξ z ∂unif = 1 := by
  obtain ⟨v0, hv, w0, hw, p, q, hp, hq, hlt, hs⟩ := V_step h hj
  have hs := hs ξ hξ
  have mono : ∀ x ∈ bd k a j, ∀ y ∈ bd k a j, x ≤ y → ξ x ≤ ξ y := by
    intro x hx y hy hxy
    rcases hxy.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (hξ.2.2 x hx y hy hlt).le
  have b0 : 0 ∈ bd k a j := by simp [bd, sel]
  have b1 : k+1 ∈ bd k a j := by simp [bd]
  have hwk : w0 ≤ k+1 := by
    rcases Finset.mem_insert.1 hw with e | e
    · exact e.le
    · exact (sel_lt h hj.le e).le
  rw [← gap_integral (l := ξ v0) (r := ξ w0) (p := p) (q := q)
    (by have := mono 0 b0 v0 hv (Nat.zero_le _); rwa [hξ.1] at this)
    (by have := mono w0 hw _ b1 hwk; rwa [hξ.2.1] at this)
    (hξ.2.2 _ hv _ hw hlt) hp hq]
  refine lintegral_congr fun z => ?_
  unfold gain
  by_cases hc : ξ v0 < z ∧ z < ξ w0
  · rw [ite_eq_left hc, ite_eq_left ((hs z).1.2 hc), (hs z).2]
  · rw [ite_eq_right hc, ite_eq_right (fun e => hc ((hs z).1.1 e))]

lemma upd_meas (A : ℕ) : Measurable fun x : (ℕ → ℝ) × ℝ => Function.update x.1 A x.2 := by
  rw [measurable_pi_iff]
  intro v
  by_cases h : v = A
  · subst h; simp only [Function.update_self]; exact measurable_snd
  · simp only [Function.update_of_ne h]; exact (measurable_pi_apply v).comp measurable_fst

lemma gain_meas (j : ℕ) : Measurable fun x : (ℕ → ℝ) × ℝ => gain k a j x.1 x.2 := by
  unfold gain
  refine Measurable.ite ((upd_meas (a j)) (Valid_meas (j+1))) ?_ measurable_const
  exact (((V_meas j).comp measurable_fst).sub ((V_meas (j+1)).comp (upd_meas (a j)))).ennreal_ofReal

end Step

/-! ### Independence of the next number -/

lemma hist_factor {α : Type*} [MeasurableSpace α] [Nonempty α] [StandardBorelSpace α] {t : ℕ} {Y : (ℕ → ℝ) → α}
    (hY : Measurable[history t] Y) :
    ∃ g : (Fin t → ℝ) → α, Measurable g ∧ Y = g ∘ fun ω i => ω i :=
  hY.exists_eq_measurable_comp

lemma fresh {α : Type*} [MeasurableSpace α] {t : ℕ} {Y : (ℕ → ℝ) → α}
    (hY : Measurable[history t] Y) {f : α × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f (Y ω, ω t) ∂streamLaw = ∫⁻ ω, ∫⁻ z, f (Y ω, z) ∂unif ∂streamLaw := by
  have hY' : Measurable Y := hY.mono (history.le t) le_rfl
  have hind : iIndepFun (fun (i : ℕ) (ω : ℕ → ℝ) => ω i) streamLaw :=
    iIndepFun_infinitePi (X := fun _ x => x) (fun _ => measurable_id)
  have h1 : IndepFun (fun (ω : ℕ → ℝ) (i : Fin t) => ω i) (fun ω : ℕ → ℝ => ω t) streamLaw := by
    have h2 := hind.indepFun_finset (Finset.range t) {t} (by simp) (fun i => measurable_pi_apply i)
    exact h2.comp (φ := fun (x : Finset.range t → ℝ) (i : Fin t) => x ⟨i, Finset.mem_range.2 i.2⟩)
      (ψ := fun (x : ({t} : Finset ℕ) → ℝ) => x ⟨t, Finset.mem_singleton_self t⟩)
      (by fun_prop) (by fun_prop)
  have h3 : IndepFun Y (fun ω : ℕ → ℝ => ω t) streamLaw := by
    rw [IndepFun_iff_Indep] at h1 ⊢
    exact indep_of_indep_of_le_left h1 hY.comap_le
  have hmt : Measurable fun ω : ℕ → ℝ => ω t := measurable_pi_apply t
  have h4 := (indepFun_iff_map_prod_eq_prod_map_map hY'.aemeasurable hmt.aemeasurable).1 h3
  have h5 : streamLaw.map (fun ω : ℕ → ℝ => ω t) = unif :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ => unif) t).map_eq
  rw [h5] at h4
  rw [← lintegral_map hf (hY'.prodMk hmt), h4, lintegral_prod _ hf.aemeasurable,
    lintegral_map hf.lintegral_prod_right' hY']

lemma coord_meas {t s : ℕ} (h : s < t) : Measurable[history t] fun ω : ℕ → ℝ => ω s :=
  (measurable_pi_apply (⟨s, h⟩ : Fin t)).comp (comap_measurable (fun (ω : ℕ → ℝ) (i : Fin t) => ω i))

lemma stream_mem : ∀ᵐ ω ∂streamLaw, ∀ i, 0 < ω i ∧ ω i < 1 := by
  rw [ae_all_iff]
  intro i
  have h : ∀ᵐ z ∂unif, 0 < z ∧ z < 1 := by
    unfold unif
    rw [← restrict_Ioo_eq_restrict_Icc]
    exact ae_restrict_mem measurableSet_Ioo
  exact (measurePreserving_eval_infinitePi (fun _ : ℕ => unif) i).quasiMeasurePreserving.ae h


/-! ### The word of a permutation -/

section Words
variable {k : ℕ} (σ : Equiv.Perm (Fin k))

/-- the word `σ 0 + 1, σ 1 + 1, …` -/
def wd (i : ℕ) : ℕ := if h : i < k then (σ ⟨i, h⟩).1 + 1 else 0

lemma wd_fin (i : Fin k) : wd σ i = (σ i).1 + 1 := by simp [wd]

lemma wd_word : Word k (wd σ) where
  pos i hi := by simp [wd, hi]
  le i hi := by simp only [wd, hi, dite_true]; exact (σ ⟨i, hi⟩).2
  inj i hi j hj h := by
    simp only [wd, hi, hj, dite_true] at h
    have := σ.injective (Fin.ext (Nat.succ_injective h))
    simpa using this

/-- the Bellman value of a permutation -/
noncomputable def bperm : ℝ := bval (rem k (wd σ) 0)

lemma bperm_nonneg : 0 ≤ bperm σ := bval_nn _

lemma S_sq_le_bperm : S k ^ 2 ≤ bperm σ := by
  refine S_sq_le_bval k _ (by simp [rem]) ?_
  unfold rem
  refine List.Nodup.map_on ?_ (List.nodup_range' (step := 1))
  intro x hx y hy hxy
  simp only [List.mem_range'_1] at hx hy
  exact (wd_word σ).inj x (by omega) y (by omega) hxy

lemma alt_even {m : ℕ} (h : 2*m+1 < k) : wd (alt k) (2*m) = 2*m+2 := by
  have h' : 2*m < k := by omega
  simp [wd, h', alt, Function.Involutive.toPerm, altFun, h]
lemma alt_odd {m : ℕ} (h : 2*m+1 < k) : wd (alt k) (2*m+1) = 2*m+1 := by
  have : (2*m+1) % 2 = 1 := by omega
  simp [wd, h, alt, Function.Involutive.toPerm, altFun, this]
lemma alt_last {m : ℕ} (h : 2*m+1 = k) : wd (alt k) (2*m) = 2*m+1 := by
  have h' : 2*m < k := by omega
  have h2 : ¬ 2*m+1 < k := by omega
  simp [wd, h', alt, Function.Involutive.toPerm, altFun, h2]

lemma alt_big {m i : ℕ} (hi : 2*m ≤ i) (hik : i < k) : 2*m < wd (alt k) i := by
  rcases Nat.even_or_odd' i with ⟨c, rfl | rfl⟩
  · by_cases h : 2*c+1 < k
    · rw [alt_even h]; omega
    · rw [alt_last (by omega)]; omega
  · rw [alt_odd hik]; omega

lemma alt_val : ∀ n m, k = 2*m+n → bval (rem k (wd (alt k)) (2*m)) = S n ^ 2
  | 0, m, h => by
      have : rem k (wd (alt k)) (2*m) = [] := by simp [rem, h]
      rw [this, bval_nil]; simp [S]
  | 1, m, h => by
      have e : rem k (wd (alt k)) (2*m+1) = [] := by simp [rem, h]
      rw [rem_succ (by omega), e, bval_cons]
      have := P_sq 0 0
      rw [P00] at this
      simp only [List.filter_nil, bval_nil, S]
      rw [show (0:ℝ)^2 = 0 by norm_num] at this
      rw [← this]
  | n+2, m, h => by
      have ih := alt_val n (m+1) (by omega)
      rw [rem_succ (by omega), rem_succ (by omega), alt_even (by omega), alt_odd (by omega), bval_cons,
        show 2*m+1+1 = 2*(m+1) by ring]
      have big : ∀ x ∈ rem k (wd (alt k)) (2*(m+1)), 2*(m+1) < x := by
        intro x hx
        obtain ⟨i, h1, h2, rfl⟩ := mem_rem.1 hx
        exact alt_big h1 h2
      have f1 : (rem k (wd (alt k)) (2*(m+1))).filter (· < 2*(m+1)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx; have := big x hx; simp; omega
      have f2 : (rem k (wd (alt k)) (2*(m+1))).filter (2*(m+1) < ·) = rem k (wd (alt k)) (2*(m+1)) := by
        rw [List.filter_eq_self]
        intro x hx; have := big x hx; simp; omega
      have one : bval [2*m+1] = 1^2 := by
        rw [bval_cons]
        have := P_sq 0 0
        rw [P00] at this
        simp only [List.filter_nil, bval_nil]
        rw [show (0:ℝ)^2 = 0 by norm_num] at this
        rw [← this]
      rw [List.filter_cons, List.filter_cons, f1, f2, ite_eq_left (by simp; omega), ite_eq_right (by simp), ih, one,
        ← P_sq]
      rfl

lemma bperm_alt (k : ℕ) : bperm (alt k) = S k ^ 2 := alt_val k 0 (by simp)

end Words

/-! ### Lower bound: every online algorithm needs expected time at least `bperm σ` -/

section Lower

lemma cle {a b : ℕ} : ((a : WithTop ℕ) ≤ (b : WithTop ℕ)) ↔ a ≤ b := Nat.cast_le
lemma cinj {a b : ℕ} (h : (a : WithTop ℕ) = (b : WithTop ℕ)) : a = b := Nat.cast_injective h
lemma cE (n : ℕ) : ENat.toENNReal ((n : WithTop ℕ)) = (n : ℝ≥0∞) := ENat.toENNReal_coe n
lemma pair_meas {Ω β γ : Type*} [MeasurableSpace Ω] [MeasurableSpace β] [MeasurableSpace γ]
    {f : Ω → β} {g : Ω → γ} (hf : Measurable f) (hg : Measurable g) : Measurable fun ω => (f ω, g ω) :=
  hf.prodMk hg

variable {k : ℕ} {σ : Equiv.Perm (Fin k)}

lemma lower_set_card (s : Finset (Fin k)) (h : ∀ i ∈ s, ∀ j ≤ i, j ∈ s) (i : Fin k) :
    i ∈ s ↔ i.1 < s.card := by
  constructor
  · intro hi
    have : Finset.Iic i ⊆ s := fun j hj => h i hi j (Finset.mem_Iic.1 hj)
    have := Finset.card_le_card this
    rw [Fin.card_Iic] at this; omega
  · intro hi
    by_contra hn
    have : s ⊆ Finset.Iio i := fun j hj => Finset.mem_Iio.2 (by
      by_contra hc; exact hn (h j hj i (not_lt.1 hc)))
    have := Finset.card_le_card this
    rw [Fin.card_Iio] at this; omega

open Classical in
/-- number of selections up to time `t` -/
noncomputable def cnt (τ : Fin k → (ℕ → ℝ) → WithTop ℕ) (t : ℕ) (ω : ℕ → ℝ) : ℕ :=
  ∑ i, if τ i ω ≤ (t : WithTop ℕ) then 1 else 0

open Classical in
/-- partial embedding at time `t` -/
noncomputable def emb (σ : Equiv.Perm (Fin k)) (τ : Fin k → (ℕ → ℝ) → WithTop ℕ) (t : ℕ) (ω : ℕ → ℝ) (v : ℕ) : ℝ :=
  if v = k+1 then 1 else if h : 0 < v ∧ v - 1 < k then
    ∑ s ∈ Finset.range t, if τ (σ.symm ⟨v-1, h.2⟩) ω = ((s+1 : ℕ) : WithTop ℕ) then ω s else 0
  else 0

lemma cnt_meas {Ω : Type*} [MeasurableSpace Ω] {p : Fin k → Ω → Prop} [∀ i ω, Decidable (p i ω)]
    (h : ∀ i, MeasurableSet {ω | p i ω}) : Measurable fun ω => ∑ i, if p i ω then (1:ℕ) else 0 :=
  Finset.measurable_sum _ fun i _ => Measurable.ite (h i) measurable_const measurable_const

lemma sum_meas {Ω : Type*} [MeasurableSpace Ω] {t : ℕ} {p : ℕ → Ω → Prop} [∀ i ω, Decidable (p i ω)]
    {f : ℕ → Ω → ℝ} (h : ∀ i < t, MeasurableSet {ω | p i ω}) (hf : ∀ i < t, Measurable (f i)) :
    Measurable fun ω => ∑ s ∈ Finset.range t, if p s ω then f s ω else 0 :=
  Finset.measurable_sum _ fun i hi => Measurable.ite (h i (Finset.mem_range.1 hi))
    (hf i (Finset.mem_range.1 hi)) measurable_const

lemma emb_meas (A : OnlineEmbedding σ) (t : ℕ) : Measurable[history t] (emb σ A.τ t) := by
  rw [@measurable_pi_iff _ _ _ (history t)]
  intro v
  unfold emb
  by_cases h1 : v = k+1
  · simp only [h1, ite_true]; exact @measurable_const _ _ _ (history t) _
  · simp only [h1, ite_false]
    by_cases h2 : 0 < v ∧ v - 1 < k
    · simp only [h2, and_self, dite_true]
      exact @sum_meas _ (history t) t _ _ (fun s ω => ω s)
        (fun s hs => (A.stopping _).measurableSet_eq_le (i := s+1) (Nat.succ_le_of_lt hs)) (fun s hs => coord_meas hs)
    · simp only [h2, dite_false]; exact @measurable_const _ _ _ (history t) _

lemma state_meas (A : OnlineEmbedding σ) (t : ℕ) :
    Measurable[history t] fun ω => (cnt A.τ t ω, emb σ A.τ t ω) := by
  refine @pair_meas _ _ _ (history t) _ _ _ _ ?_ (emb_meas A t)
  exact @cnt_meas k _ (history t) (fun i ω => A.τ i ω ≤ (t : WithTop ℕ)) _ (fun i => A.stopping i t)

/-- the good event for a sample -/
structure Good (σ : Equiv.Perm (Fin k)) (τ : Fin k → (ℕ → ℝ) → WithTop ℕ) (ω : ℕ → ℝ) (tm : Fin k → ℕ) : Prop where
  eq : ∀ i, τ i ω = (tm i : WithTop ℕ)
  one : ∀ i, 1 ≤ tm i
  mono : StrictMono tm
  iso : ∀ i j, ω (tm i - 1) < ω (tm j - 1) ↔ σ i < σ j
  mem : ∀ i, 0 < ω i ∧ ω i < 1

variable {τ : Fin k → (ℕ → ℝ) → WithTop ℕ} {ω : ℕ → ℝ} {tm : Fin k → ℕ}

lemma Good.cnt_iff (g : Good σ τ ω tm) (t : ℕ) (i : Fin k) : i.1 < cnt τ t ω ↔ tm i ≤ t := by
  classical
  have e : cnt τ t ω = (Finset.univ.filter fun i => tm i ≤ t).card := by
    unfold cnt
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [g.eq, cle]
  rw [e, ← lower_set_card]
  · simp
  · intro i hi j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact (g.mono.monotone hj).trans hi

lemma cnt_le (t : ℕ) : cnt τ t ω ≤ k := by
  classical
  unfold cnt
  calc _ ≤ ∑ _i : Fin k, 1 := Finset.sum_le_sum fun i _ => by split_ifs <;> simp
    _ = k := by simp

lemma emb_wd (t : ℕ) (i : Fin k) : emb σ τ t ω (wd σ i) =
    ∑ s ∈ Finset.range t, if τ i ω = ((s+1 : ℕ) : WithTop ℕ) then ω s else 0 := by
  have h2 : ¬ (σ i).1 = k := (σ i).2.ne
  rw [wd_fin]; unfold emb
  simp [h2]

lemma Good.emb_sel (g : Good σ τ ω tm) {t : ℕ} {i : Fin k} (h : tm i ≤ t) :
    emb σ τ t ω (wd σ i) = ω (tm i - 1) := by
  have h1 := g.one i
  rw [emb_wd, Finset.sum_eq_single (tm i - 1)]
  · rw [ite_eq_left]; rw [g.eq]; congr 1; omega
  · intro s _ hs
    rw [ite_eq_right]; rw [g.eq]; intro e
    have := cinj e; omega
  · intro hn; exact absurd (Finset.mem_range.2 (by omega)) hn

lemma emb_zero (t : ℕ) : emb σ τ t ω 0 = 0 := by simp [emb]
lemma emb_top (t : ℕ) : emb σ τ t ω (k+1) = 1 := by simp [emb]

lemma Good.valid (g : Good σ τ ω tm) (t : ℕ) : Valid k (wd σ) (cnt τ t ω) (emb σ τ t ω) := by
  refine ⟨emb_zero t, emb_top t, ?_⟩
  have cls : ∀ x ∈ bd k (wd σ) (cnt τ t ω), x = k+1 ∨ x = 0 ∨ ∃ i : Fin k, tm i ≤ t ∧ x = wd σ i := by
    intro x hx
    simp only [bd, sel, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hx
    rcases hx with h | h | ⟨i, hi, rfl⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · have hik : i < k := hi.trans_le (cnt_le t)
      exact Or.inr (Or.inr ⟨⟨i, hik⟩, (g.cnt_iff t ⟨i, hik⟩).1 hi, rfl⟩)
  intro x hx y hy hxy
  rcases cls x hx with rfl | rfl | ⟨i, hi, rfl⟩ <;> rcases cls y hy with rfl | rfl | ⟨j, hj, rfl⟩
  · omega
  · omega
  · have := (wd_word σ).le j j.2; omega
  · rw [emb_zero, emb_top]; exact one_pos
  · omega
  · rw [emb_zero, g.emb_sel hj]; exact (g.mem _).1
  · rw [emb_top, g.emb_sel hi]; exact (g.mem _).2
  · omega
  · rw [g.emb_sel hi, g.emb_sel hj, g.iso]
    rw [wd_fin, wd_fin] at hxy
    exact Fin.lt_def.2 (by omega)

lemma Good.step_no (g : Good σ τ ω tm) {t : ℕ} (h : ∀ i, tm i ≠ t+1) :
    cnt τ (t+1) ω = cnt τ t ω ∧ emb σ τ (t+1) ω = emb σ τ t ω := by
  classical
  constructor
  · unfold cnt
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [g.eq, cle]
    have := h i
    exact ite_congr (propext ⟨fun _ => by omega, fun _ => by omega⟩) (fun _ => rfl) (fun _ => rfl)
  · funext v
    unfold emb
    split_ifs with h1 h2
    · rfl
    · rw [Finset.sum_range_succ, ite_eq_right, add_zero]
      rw [g.eq]; intro e; exact h _ (cinj e)
    · rfl

lemma Good.step_yes (g : Good σ τ ω tm) {t : ℕ} {j : Fin k} (h : tm j = t+1) :
    cnt τ t ω = j ∧ cnt τ (t+1) ω = j+1 ∧
      emb σ τ (t+1) ω = Function.update (emb σ τ t ω) (wd σ j) (ω t) := by
  classical
  have a1 : cnt τ t ω = j := by
    refine le_antisymm (not_lt.1 fun hc => ?_) (not_lt.1 fun hc => ?_)
    · have := (g.cnt_iff t j).1 hc; omega
    · have hk : cnt τ t ω < k := hc.trans j.2
      have h2 := (g.cnt_iff t ⟨_, hk⟩).not.1 (lt_irrefl _)
      have := g.mono (show (⟨_, hk⟩ : Fin k) < j from hc)
      omega
  have a2 : cnt τ (t+1) ω = j+1 := by
    refine le_antisymm (not_lt.1 fun hc => ?_) ((g.cnt_iff (t+1) j).2 h.le)
    have hk : j.1+1 < k := hc.trans_le (cnt_le _)
    have h2 := (g.cnt_iff (t+1) ⟨_, hk⟩).1 hc
    have := g.mono (show j < (⟨_, hk⟩ : Fin k) from Fin.lt_def.2 (by simp))
    omega
  refine ⟨a1, a2, ?_⟩
  funext v
  by_cases hv : v = wd σ j
  · subst hv
    rw [Function.update_self, g.emb_sel h.le, h]; simp
  · rw [Function.update_of_ne hv]
    unfold emb
    split_ifs with h1 h2
    · rfl
    · rw [Finset.sum_range_succ, ite_eq_right, add_zero]
      rw [g.eq]; intro e
      have e' := cinj e
      have e2 : σ.symm ⟨v-1, h2.2⟩ = j := g.mono.injective (e'.trans h.symm)
      apply hv
      rw [wd_fin, ← e2, Equiv.apply_symm_apply]
      simp; omega
    · rfl

open Classical in
/-- total expected gain at state `(j, ξ)` when the next number is `z` -/
noncomputable def psi (k : ℕ) (a : ℕ → ℕ) (x : (ℕ × (ℕ → ℝ)) × ℝ) : ℝ≥0∞ :=
  ∑ j ∈ Finset.range k, if x.1.1 = j ∧ Valid k a j x.1.2 then gain k a j x.1.2 x.2 else 0

lemma psi_meas (a : ℕ → ℕ) : Measurable (psi k a) := by
  classical
  unfold psi
  refine Finset.measurable_sum _ fun j _ => Measurable.ite ?_ ?_ measurable_const
  · have m1 : Measurable fun x : (ℕ × (ℕ → ℝ)) × ℝ => x.1.1 := by fun_prop
    have m2 : Measurable fun x : (ℕ × (ℕ → ℝ)) × ℝ => x.1.2 := by fun_prop
    exact (m1 (measurableSet_singleton j)).inter (m2 (Valid_meas j))
  · exact (gain_meas j).comp (f := fun x : (ℕ × (ℕ → ℝ)) × ℝ => (x.1.2, x.2)) (by fun_prop)

lemma psi_eq {a : ℕ → ℕ} {j : ℕ} {ξ : ℕ → ℝ} (hj : j < k) (hv : Valid k a j ξ) (z : ℝ) :
    psi k a ((j, ξ), z) = gain k a j ξ z := by
  classical
  unfold psi
  rw [Finset.sum_eq_single j]
  · simp [hv]
  · intro i _ hi; rw [ite_eq_right]; rintro ⟨h, _⟩; exact hi h.symm
  · intro h; exact absurd (Finset.mem_range.2 hj) h

lemma psi_ge {a : ℕ → ℕ} {j : ℕ} {ξ : ℕ → ℝ} (hj : ¬ j < k) (z : ℝ) : psi k a ((j, ξ), z) = 0 := by
  classical
  unfold psi
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [ite_eq_right]; rintro ⟨h, _⟩
  have h' : j = i := h
  exact hj (h' ▸ Finset.mem_range.1 hi)

open Classical in
lemma psi_int {a : ℕ → ℕ} (h : Word k a) {j : ℕ} {ξ : ℕ → ℝ} (hv : Valid k a j ξ) :
    ∫⁻ z, psi k a ((j, ξ), z) ∂unif = if j < k then 1 else 0 := by
  split_ifs with hj
  · simp_rw [psi_eq hj hv]; exact gain_int h hj hv
  · simp_rw [psi_ge hj]; simp

open Classical in
/-- truncated potential at time `t` -/
noncomputable def Wt (σ : Equiv.Perm (Fin k)) (τ : Fin k → (ℕ → ℝ) → WithTop ℕ) (t : ℕ) (ω : ℕ → ℝ) : ℝ≥0∞ :=
  if cnt τ t ω < k then min (ENNReal.ofReal (V k (wd σ) (cnt τ t ω) (emb σ τ t ω))) (ENNReal.ofReal (bperm σ))
  else 0

lemma Good.W_step (g : Good σ τ ω tm) (t : ℕ) :
    Wt σ τ t ω ≤ Wt σ τ (t+1) ω + psi k (wd σ) ((cnt τ t ω, emb σ τ t ω), ω t) := by
  by_cases hj : cnt τ t ω < k
  swap
  · unfold Wt; rw [ite_eq_right hj]; exact zero_le
  by_cases hn : ∀ i, tm i ≠ t+1
  · obtain ⟨h1, h2⟩ := g.step_no hn
    unfold Wt; rw [h1, h2]; exact le_self_add
  · push Not at hn
    obtain ⟨j, hj'⟩ := hn
    obtain ⟨h1, h2, h3⟩ := g.step_yes hj'
    have v1 := g.valid t
    have v2 := g.valid (t+1)
    rw [psi_eq hj v1]
    rw [h2, h3] at v2
    rw [h1] at v1
    unfold Wt gain
    rw [h1, h2, h3, ite_eq_left j.2, ite_eq_left v2]
    have hV := V_nonneg (wd_word σ) (Nat.succ_le_of_lt j.2) v2
    set x := V k (wd σ) j (emb σ τ t ω)
    set y := V k (wd σ) (j+1) (Function.update (emb σ τ t ω) (wd σ j) (ω t)) with hy
    have key : min (ENNReal.ofReal x) (ENNReal.ofReal (bperm σ)) ≤
        min (ENNReal.ofReal y) (ENNReal.ofReal (bperm σ)) + ENNReal.ofReal (x - y) := by
      rcases le_total (ENNReal.ofReal y) (ENNReal.ofReal (bperm σ)) with h | h
      · rw [min_eq_left h]
        refine (min_le_left _ _).trans ?_
        refine le_trans (ENNReal.ofReal_le_ofReal (by linarith)) ENNReal.ofReal_add_le
      · rw [min_eq_right h]
        exact (min_le_right _ _).trans le_self_add
    split_ifs with hk
    · exact key
    · have hk' : j.1 + 1 = k := by have := j.2; omega
      have : y = 0 := by
        rw [hy]; generalize Function.update (emb σ τ t ω) (wd σ j) (ω t) = ξ
        rw [hk']; exact V_last ξ
      rw [this, ENNReal.ofReal_zero, min_eq_left zero_le] at key
      rw [this]; exact key

lemma good_ae (A : OnlineEmbedding σ) : ∀ᵐ ω ∂streamLaw, ∃ tm, Good σ A.τ ω tm := by
  filter_upwards [A.embeds, stream_mem] with ω ⟨tm, h1, h2, h3, h4⟩ h5
  exact ⟨tm, h1, h2, h3, h4, h5⟩

open Classical in
lemma ind_meas (A : OnlineEmbedding σ) (t : ℕ) :
    Measurable fun ω => if cnt A.τ t ω < k then (1:ℝ≥0∞) else 0 := by
  have : Measurable (cnt A.τ t) := ((state_meas A t).mono (history.le t) le_rfl).fst
  exact Measurable.ite (this measurableSet_Iio) measurable_const measurable_const

open Classical in
lemma W_int (A : OnlineEmbedding σ) (t : ℕ) :
    ∫⁻ ω, Wt σ A.τ t ω ∂streamLaw ≤ ∫⁻ ω, Wt σ A.τ (t+1) ω ∂streamLaw +
      ∫⁻ ω, (if cnt A.τ t ω < k then 1 else 0) ∂streamLaw := by
  have hm : Measurable fun ω => psi k (wd σ) ((cnt A.τ t ω, emb σ A.τ t ω), ω t) :=
    (psi_meas _).comp (((state_meas A t).mono (history.le t) le_rfl).prodMk (measurable_pi_apply t))
  have h1 : ∫⁻ ω, psi k (wd σ) ((cnt A.τ t ω, emb σ A.τ t ω), ω t) ∂streamLaw =
      ∫⁻ ω, (if cnt A.τ t ω < k then 1 else 0) ∂streamLaw := by
    rw [fresh (state_meas A t) (psi_meas (wd σ))]
    refine lintegral_congr_ae ?_
    filter_upwards [good_ae A] with ω ⟨tm, g⟩
    exact psi_int (wd_word σ) (g.valid t)
  rw [← h1, ← lintegral_add_right _ hm]
  refine lintegral_mono_ae ?_
  filter_upwards [good_ae A] with ω ⟨tm, g⟩
  exact g.W_step t

open Classical in
lemma W_sum (A : OnlineEmbedding σ) : ∀ n, ∫⁻ ω, Wt σ A.τ 0 ω ∂streamLaw ≤
    ∫⁻ ω, Wt σ A.τ n ω ∂streamLaw +
      ∑ t ∈ Finset.range n, ∫⁻ ω, (if cnt A.τ t ω < k then 1 else 0) ∂streamLaw
  | 0 => by simp
  | n+1 => by
      refine (W_sum A n).trans ?_
      rw [Finset.sum_range_succ]
      calc _ ≤ (∫⁻ ω, Wt σ A.τ (n+1) ω ∂streamLaw +
          ∫⁻ ω, (if cnt A.τ n ω < k then 1 else 0) ∂streamLaw) + _ := by gcongr; exact W_int A n
        _ = _ := by ring

lemma Good.run_eq (g : Good σ τ ω tm) (hk : 0 < k) :
    (⨆ i, ENat.toENNReal (τ i ω)) = (tm ⟨k-1, by omega⟩ : ℝ≥0∞) := by
  refine le_antisymm (iSup_le fun i => ?_) (le_iSup_of_le ⟨k-1, by omega⟩ ?_)
  · rw [g.eq, cE]
    have : tm i ≤ tm ⟨k-1, by omega⟩ := g.mono.monotone (Fin.le_def.2 (by simp; omega))
    exact_mod_cast this
  · rw [g.eq, cE]

open Classical in
lemma Good.sum_le (g : Good σ τ ω tm) (hk : 0 < k) (n : ℕ) :
    ∑ t ∈ Finset.range n, (if cnt τ t ω < k then (1:ℝ≥0∞) else 0) ≤ ⨆ i, ENat.toENNReal (τ i ω) := by
  rw [g.run_eq hk, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : ((Finset.range n).filter fun t => cnt τ t ω < k) ⊆ Finset.range (tm ⟨k-1, by omega⟩) := by
    intro t ht
    have ht' := (Finset.mem_filter.1 ht).2
    refine Finset.mem_range.2 (not_le.1 fun hc => ?_)
    have := (g.cnt_iff t ⟨k-1, by omega⟩).2 hc
    simp at this; omega
  have := Finset.card_le_card this
  rw [Finset.card_range] at this
  exact_mod_cast this

open Classical in
lemma Good.mul_le (g : Good σ τ ω tm) (hk : 0 < k) (n : ℕ) :
    (n:ℝ≥0∞) * (if cnt τ n ω < k then (1:ℝ≥0∞) else 0) ≤ ⨆ i, ENat.toENNReal (τ i ω) := by
  split_ifs with h
  · rw [g.run_eq hk, mul_one]
    have : n ≤ tm ⟨k-1, by omega⟩ := by
      by_contra hc
      have := (g.cnt_iff n ⟨k-1, by omega⟩).2 (by omega)
      simp at this; omega
    exact_mod_cast this
  · simp

lemma lower_bound (A : OnlineEmbedding σ) : ENNReal.ofReal (bperm σ) ≤ A.expectedTime := by
  classical
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    have : bperm σ = 0 := by simp [bperm, rem, bval_nil]
    rw [this]; simp
  by_cases hE : A.expectedTime = ⊤
  · rw [hE]; exact le_top
  have h0 : ∫⁻ ω, Wt σ A.τ 0 ω ∂streamLaw = ENNReal.ofReal (bperm σ) := by
    have : ∫⁻ ω, Wt σ A.τ 0 ω ∂streamLaw = ∫⁻ _ω, ENNReal.ofReal (bperm σ) ∂streamLaw := by
      refine lintegral_congr_ae ?_
      filter_upwards [good_ae A] with ω ⟨tm, g⟩
      have hc : cnt A.τ 0 ω = 0 := by
        by_contra hne
        have := (g.cnt_iff 0 ⟨0, hk⟩).1 (Nat.pos_of_ne_zero hne)
        have := g.one ⟨0, hk⟩
        omega
      have hv := g.valid 0
      unfold Wt
      rw [hc] at hv ⊢
      rw [ite_eq_left hk, V_zero (wd_word σ) hv]; exact min_self _
    rw [this]; simp
  have hs : ∀ n, ∑ t ∈ Finset.range n, ∫⁻ ω, (if cnt A.τ t ω < k then (1:ℝ≥0∞) else 0) ∂streamLaw ≤ A.expectedTime := by
    intro n
    rw [← lintegral_finsetSum _ fun t _ => ind_meas A t]
    refine lintegral_mono_ae ?_
    filter_upwards [good_ae A] with ω ⟨tm, g⟩
    exact g.sum_le hk n
  have hp : ∀ n : ℕ, (n:ℝ≥0∞) * ∫⁻ ω, (if cnt A.τ n ω < k then (1:ℝ≥0∞) else 0) ∂streamLaw ≤ A.expectedTime := by
    intro n
    rw [← lintegral_const_mul _ (ind_meas A n)]
    refine lintegral_mono_ae ?_
    filter_upwards [good_ae A] with ω ⟨tm, g⟩
    exact g.mul_le hk n
  have hW : ∀ n, ∫⁻ ω, Wt σ A.τ n ω ∂streamLaw ≤
      ENNReal.ofReal (bperm σ) * ∫⁻ ω, (if cnt A.τ n ω < k then (1:ℝ≥0∞) else 0) ∂streamLaw := by
    intro n
    rw [← lintegral_const_mul _ (ind_meas A n)]
    refine lintegral_mono fun ω => ?_
    unfold Wt
    split_ifs
    · rw [mul_one]; exact min_le_right _ _
    · simp
  have hfin : ∀ n : ℕ, 0 < n → ENNReal.ofReal (bperm σ) ≤
      ENNReal.ofReal (bperm σ) * (A.expectedTime * (n:ℝ≥0∞)⁻¹) + A.expectedTime := by
    intro n hn
    rw [← h0]
    refine (W_sum A n).trans (add_le_add ((hW n).trans ?_) (hs n))
    rw [h0]
    gcongr
    rw [← div_eq_mul_inv, ENNReal.le_div_iff_mul_le (Or.inl (by simp; omega)) (Or.inl (by simp)), mul_comm]
    exact hp n
  have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal (bperm σ) * (A.expectedTime * (n:ℝ≥0∞)⁻¹) + A.expectedTime)
      atTop (𝓝 (ENNReal.ofReal (bperm σ) * (A.expectedTime * 0) + A.expectedTime)) := by
    refine Tendsto.add ?_ tendsto_const_nhds
    exact ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero (Or.inr hE))
      (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero, mul_zero, zero_add] at hlim
  exact ge_of_tendsto hlim ((eventually_gt_atTop 0).mono hfin)

end Lower


/-! ### Upper bound: the greedy algorithm for the potential -/

section Upper
variable {k : ℕ} (σ : Equiv.Perm (Fin k))

open Classical in
/-- one step of the optimal algorithm: select `z` iff this decreases the potential -/
noncomputable def stp (k : ℕ) (a : ℕ → ℕ) (x : ℕ × (ℕ → ℝ)) (z : ℝ) : ℕ × (ℕ → ℝ) :=
  if x.1 < k ∧ Valid k a (x.1+1) (Function.update x.2 (a x.1) z) ∧
    V k a (x.1+1) (Function.update x.2 (a x.1) z) < V k a x.1 x.2
  then (x.1+1, Function.update x.2 (a x.1) z) else x

/-- the state of the optimal algorithm at time `t` -/
noncomputable def st (k : ℕ) (a : ℕ → ℕ) : ℕ → (ℕ → ℝ) → ℕ × (ℕ → ℝ)
  | 0, _ => (0, fun v => if v = k+1 then 1 else 0)
  | t+1, ω => stp k a (st k a t ω) (ω t)

lemma stp_meas (a : ℕ → ℕ) : Measurable fun x : (ℕ × (ℕ → ℝ)) × ℝ => stp k a x.1 x.2 := by
  classical
  have h : Measurable fun y : ℕ × ((ℕ → ℝ) × ℝ) => stp k a (y.1, y.2.1) y.2.2 := by
    refine measurable_from_prod_countable_right fun j => ?_
    have e : (fun y : (ℕ → ℝ) × ℝ => stp k a (j, y.1) y.2) = fun y =>
        if j < k ∧ Valid k a (j+1) (Function.update y.1 (a j) y.2) ∧
          V k a (j+1) (Function.update y.1 (a j) y.2) < V k a j y.1
        then (j+1, Function.update y.1 (a j) y.2) else (j, y.1) := rfl
    show Measurable (fun y : (ℕ → ℝ) × ℝ => stp k a (j, y.1) y.2)
    rw [e]
    refine Measurable.ite ?_ ?_ ?_
    · simp only [ofPred_and]
      refine (MeasurableSet.const _).inter ((upd_meas (a j) (Valid_meas (j+1))).inter ?_)
      exact measurableSet_lt ((V_meas (j+1)).comp (upd_meas (a j))) ((V_meas j).comp measurable_fst)
    · exact measurable_const.prodMk (upd_meas (a j))
    · exact measurable_const.prodMk measurable_fst
  exact h.comp (f := fun x : (ℕ × (ℕ → ℝ)) × ℝ => (x.1.1, (x.1.2, x.2))) (by fun_prop)

lemma st_step_meas {Ω : Type*} [MeasurableSpace Ω] {a : ℕ → ℕ} {f : Ω → ℕ × (ℕ → ℝ)} {g : Ω → ℝ}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun ω => stp k a (f ω) (g ω) :=
  (stp_meas a).comp (hf.prodMk hg)

lemma st_meas (a : ℕ → ℕ) : ∀ t, Measurable[history t] (st k a t)
  | 0 => @measurable_const _ _ _ (history 0) _
  | t+1 => @st_step_meas k _ (history (t+1)) a (st k a t) (fun ω => ω t)
      ((st_meas a t).mono (history.mono (Nat.le_succ t)) le_rfl) (coord_meas (Nat.lt_succ_self t))

lemma st_valid {a : ℕ → ℕ} (ω : ℕ → ℝ) : ∀ t, Valid k a (st k a t ω).1 (st k a t ω).2
  | 0 => by
      refine ⟨by simp [st], by simp [st], ?_⟩
      intro v hv w hw hvw
      simp only [st, bd, sel, Finset.range_zero, Finset.image_empty, Finset.mem_insert,
        Finset.notMem_empty, or_false] at hv hw ⊢
      have h1 : v = 0 := by omega
      have h2 : w = k+1 := by omega
      subst h1; subst h2; simp
  | t+1 => by
      have ih : Valid k a (st k a t ω).1 (st k a t ω).2 := st_valid ω t
      simp only [st]; unfold stp
      split_ifs with h
      · exact h.2.1
      · exact ih

lemma st_le {a : ℕ → ℕ} (ω : ℕ → ℝ) : ∀ t, (st k a t ω).1 ≤ k
  | 0 => by simp [st]
  | t+1 => by
      have ih := st_le (a := a) ω t
      simp only [st]; unfold stp
      split_ifs with h
      · exact h.1
      · exact ih

/-- a step either keeps the state or appends the current number -/
lemma st_cases {a : ℕ → ℕ} (ω : ℕ → ℝ) (t : ℕ) : st k a (t+1) ω = st k a t ω ∨
    ((st k a t ω).1 < k ∧
      st k a (t+1) ω = ((st k a t ω).1+1, Function.update (st k a t ω).2 (a (st k a t ω).1) (ω t))) := by
  simp only [st]; unfold stp
  split_ifs with h
  · exact Or.inr ⟨h.1, rfl⟩
  · exact Or.inl rfl

lemma st_mono {a : ℕ → ℕ} (ω : ℕ → ℝ) : Monotone fun t => (st k a t ω).1 := by
  refine monotone_nat_of_le_succ fun t => ?_
  rcases st_cases (k := k) (a := a) ω t with h | h
  · rw [h]
  · rw [h.2]; exact Nat.le_succ _

/-- exact balance of the potential -/
lemma st_bal {a : ℕ → ℕ} (h : Word k a) (ω : ℕ → ℝ) (t : ℕ) :
    ENNReal.ofReal (V k a (st k a t ω).1 (st k a t ω).2) =
      ENNReal.ofReal (V k a (st k a (t+1) ω).1 (st k a (t+1) ω).2) + psi k a (st k a t ω, ω t) := by
  have hv := st_valid (k := k) (a := a) ω t
  have hv' := st_valid (k := k) (a := a) ω (t+1)
  have hle := st_le (k := k) (a := a) ω (t+1)
  have hc : st k a (t+1) ω = stp k a (st k a t ω) (ω t) := rfl
  rw [hc] at hv' hle ⊢
  generalize st k a t ω = x at *
  obtain ⟨j, ξ⟩ := x
  simp only at hv ⊢
  by_cases hj : j < k
  swap
  · rw [psi_ge hj, add_zero]
    unfold stp; rw [ite_eq_right (fun e => hj e.1)]
  rw [psi_eq hj hv]
  unfold stp gain at *
  by_cases h1 : Valid k a (j+1) (Function.update ξ (a j) (ω t))
  · by_cases h2 : V k a (j+1) (Function.update ξ (a j) (ω t)) < V k a j ξ
    · rw [ite_eq_left ⟨hj, h1, h2⟩, ite_eq_left h1,
        ← ENNReal.ofReal_add (V_nonneg h hj h1) (by linarith)]
      congr 1; simp
    · rw [ite_eq_right (fun e => h2 e.2.2), ite_eq_left h1, ENNReal.ofReal_of_nonpos (p := _ - _) (by linarith),
        add_zero]
  · rw [ite_eq_right (fun e => h1 e.2.1), ite_eq_right h1, add_zero]

open Classical in
/-- indicator that the algorithm is still running at time `t` -/
noncomputable def act (k : ℕ) (a : ℕ → ℕ) (t : ℕ) (ω : ℕ → ℝ) : ℝ≥0∞ := if (st k a t ω).1 < k then 1 else 0

lemma act_meas (a : ℕ → ℕ) (t : ℕ) : Measurable (act k a t) := by
  have : Measurable fun ω => (st k a t ω).1 := ((st_meas (k := k) a t).mono (history.le t) le_rfl).fst
  exact Measurable.ite (this measurableSet_Iio) measurable_const measurable_const

lemma act_sum {a : ℕ → ℕ} (h : Word k a) : ∀ n, ∑ t ∈ Finset.range n, ∫⁻ ω, act k a t ω ∂streamLaw +
    ∫⁻ ω, ENNReal.ofReal (V k a (st k a n ω).1 (st k a n ω).2) ∂streamLaw =
      ENNReal.ofReal (bval (rem k a 0))
  | 0 => by
      have : ∀ ω, V k a (st k a 0 ω).1 (st k a 0 ω).2 = bval (rem k a 0) :=
        fun ω => V_zero h (st_valid ω 0)
      simp [this]
  | n+1 => by
      have hm : Measurable fun ω => psi k a (st k a n ω, ω n) :=
        (psi_meas _).comp (((st_meas a n).mono (history.le n) le_rfl).prodMk (measurable_pi_apply n))
      have h1 : ∫⁻ ω, psi k a (st k a n ω, ω n) ∂streamLaw = ∫⁻ ω, act k a n ω ∂streamLaw := by
        rw [fresh (st_meas a n) (psi_meas a)]
        exact lintegral_congr fun ω => psi_int h (st_valid ω n)
      rw [← act_sum h n, Finset.sum_range_succ, add_assoc, ← h1]
      congr 1
      simp_rw [st_bal h _ n]
      rw [lintegral_add_right _ hm, add_comm]

lemma act_tsum {a : ℕ → ℕ} (h : Word k a) :
    ∫⁻ ω, ∑' t, act k a t ω ∂streamLaw ≤ ENNReal.ofReal (bval (rem k a 0)) := by
  rw [lintegral_tsum fun t => (act_meas a t).aemeasurable]
  refine ENNReal.tsum_le_of_sum_range_le fun n => ?_
  rw [← act_sum h n]; exact le_self_add

open Classical in
/-- time of the `i`-th selection of the optimal algorithm -/
noncomputable def tau (k : ℕ) (a : ℕ → ℕ) (i : ℕ) (ω : ℕ → ℝ) : WithTop ℕ :=
  if h : ∃ t, i < (st k a t ω).1 then ((Nat.find h : ℕ) : WithTop ℕ) else ⊤

lemma tau_le {a : ℕ → ℕ} (i : ℕ) (ω : ℕ → ℝ) (t : ℕ) :
    tau k a i ω ≤ (t : WithTop ℕ) ↔ i < (st k a t ω).1 := by
  classical
  unfold tau
  split_ifs with h
  · rw [cle, Nat.find_le_iff]
    constructor
    · rintro ⟨m, hm, h1⟩; exact h1.trans_le (st_mono ω hm)
    · intro h1; exact ⟨t, le_rfl, h1⟩
  · constructor
    · intro h1; exact absurd (top_le_iff.1 h1) (WithTop.natCast_ne_top t)
    · intro h1; exact absurd ⟨t, h1⟩ h

lemma tau_le_tsum {a : ℕ → ℕ} {i : ℕ} (hi : i < k) (ω : ℕ → ℝ) :
    ENat.toENNReal (tau k a i ω) ≤ ∑' t, act k a t ω := by
  classical
  have key : ∀ n : ℕ, (∀ t < n, ¬ i < (st k a t ω).1) → (n:ℝ≥0∞) ≤ ∑' t, act k a t ω := by
    intro n hn
    refine le_trans (le_of_eq ?_) (_root_.sum_le_tsum (Finset.range n))
    have : ∀ t ∈ Finset.range n, act k a t ω = 1 := by
      intro t ht
      have := hn t (Finset.mem_range.1 ht)
      unfold act; exact ite_eq_left (by omega)
    rw [Finset.sum_congr rfl this]; simp
  unfold tau
  split_ifs with h
  · rw [cE]; exact key _ fun t ht => Nat.find_min h ht
  · push Not at h
    have : ∑' t, act k a t ω = ⊤ := by
      refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
      obtain ⟨n, hn⟩ := exists_nat_ge r
      exact le_trans (by exact_mod_cast hn) (key n fun t _ => not_lt.2 (h t))
    rw [this]; exact le_top

/-- values and jump times recorded in the state -/
lemma st_rec {a : ℕ → ℕ} (h : Word k a) (ω : ℕ → ℝ) : ∀ t, ∀ i < (st k a t ω).1,
    ∃ s, s < t ∧ (st k a s ω).1 = i ∧ (st k a (s+1) ω).1 = i+1 ∧ (st k a t ω).2 (a i) = ω s
  | 0, i, hi => by simp [st] at hi
  | t+1, i, hi => by
      rcases st_cases (k := k) (a := a) ω t with e | ⟨hk, e⟩
      · rw [e] at hi ⊢
        obtain ⟨s, h1, h2, h3, h4⟩ := st_rec h ω t i hi
        exact ⟨s, by omega, h2, h3, h4⟩
      · by_cases hi' : i = (st k a t ω).1
        · refine ⟨t, by omega, hi'.symm, by rw [e, hi'], ?_⟩
          rw [e, hi']; simp
        · have hi2 : i < (st k a t ω).1 := by rw [e] at hi; simp only at hi; omega
          obtain ⟨s, h1, h2, h3, h4⟩ := st_rec h ω t i hi2
          refine ⟨s, by omega, h2, h3, ?_⟩
          rw [e]; simp only
          rw [Function.update_of_ne, h4]
          intro e'; exact hi' (h.inj i (by omega) _ hk e')

lemma tau_eq {a : ℕ → ℕ} {ω : ℕ → ℝ} {i s : ℕ} (h1 : (st k a s ω).1 = i) (h2 : (st k a (s+1) ω).1 = i+1) :
    tau k a i ω = ((s+1 : ℕ) : WithTop ℕ) := by
  classical
  have h : ∃ t, i < (st k a t ω).1 := ⟨s+1, by omega⟩
  unfold tau
  rw [dite_eq_left h]
  congr 1
  rw [Nat.find_eq_iff]
  refine ⟨by omega, fun n hn hc => ?_⟩
  have := st_mono (k := k) (a := a) ω (show n ≤ s by omega)
  simp only at this; omega

/-- the optimal algorithm -/
noncomputable def optAlg : OnlineEmbedding σ where
  τ i := tau k (wd σ) i
  stopping i t := by
    have : {ω | tau k (wd σ) i ω ≤ (t : WithTop ℕ)} = (fun ω => (st k (wd σ) t ω).1) ⁻¹' Ioi i.1 := by
      ext ω; exact tau_le _ _ _
    show MeasurableSet[history t] {ω | tau k (wd σ) i ω ≤ (t : WithTop ℕ)}
    rw [this]
    exact (@Measurable.fst _ _ _ (history t) _ _ _ (st_meas (wd σ) t)) measurableSet_Ioi
  embeds := by
    have hw := wd_word σ
    have hfin : ∀ᵐ ω ∂streamLaw, ∑' t, act k (wd σ) t ω < ⊤ := by
      refine ae_lt_top (Measurable.tsum fun t => act_meas _ t) ?_
      exact ((act_tsum hw).trans_lt ENNReal.ofReal_lt_top).ne
    filter_upwards [hfin] with ω hω
    -- all letters are eventually selected
    obtain ⟨T, hT⟩ : ∃ T, (st k (wd σ) T ω).1 = k := by
      by_contra hc
      push Not at hc
      have : ∀ t, act k (wd σ) t ω = 1 := fun t => by
        have := st_le (k := k) (a := wd σ) ω t
        have := hc t
        unfold act; exact ite_eq_left (by omega)
      simp_rw [this] at hω
      simp at hω
    have hr := st_rec hw ω T
    rw [hT] at hr
    choose s h1 h2 h3 h4 using fun i : Fin k => hr i i.2
    have hv := st_valid (k := k) (a := wd σ) ω T
    rw [hT] at hv
    refine ⟨fun i => s i + 1, fun i => tau_eq (h2 i) (h3 i), fun i => Nat.succ_le_succ (Nat.zero_le _), ?_, ?_⟩
    · intro i j hij
      by_contra hc
      have := st_mono (k := k) (a := wd σ) ω (show s j ≤ s i by simp only at hc; omega)
      simp only [h2] at this
      exact absurd hij (not_lt.2 (Fin.le_def.2 this))
    · intro i j
      simp only [Nat.add_sub_cancel]
      rw [← h4, ← h4]
      have mem : ∀ i : Fin k, wd σ i ∈ bd k (wd σ) k := fun i => by
        simp only [bd, sel, Finset.mem_insert, Finset.mem_image, Finset.mem_range]
        exact Or.inr (Or.inr ⟨i, i.2, rfl⟩)
      have hm : StrictMonoOn (st k (wd σ) T ω).2 (bd k (wd σ) k : Set ℕ) :=
        fun x hx y hy hxy => hv.2.2 x hx y hy hxy
      rw [hm.lt_iff_lt (mem i) (mem j), wd_fin, wd_fin, Fin.lt_def]; omega

lemma upper_bound : (optAlg σ).expectedTime ≤ ENNReal.ofReal (bperm σ) := by
  refine le_trans (lintegral_mono fun ω => iSup_le fun i => ?_) (act_tsum (wd_word σ))
  exact tau_le_tsum i.2 ω

/-- **Bellman equation**: `β σ` is the value of the recursion. -/
theorem beta_eq : beta σ = ENNReal.ofReal (bperm σ) :=
  le_antisymm ((iInf_le _ (optAlg σ)).trans (upper_bound σ)) (le_iInf fun A => lower_bound A)

end Upper

lemma beta_alt (k : ℕ) : beta (alt k) = ENNReal.ofReal (S k ^ 2) := by rw [beta_eq, bperm_alt]

lemma alt_min (k : ℕ) (σ : Equiv.Perm (Fin k)) : beta (alt k) ≤ beta σ := by
  rw [beta_alt, beta_eq]; exact ENNReal.ofReal_le_ofReal (S_sq_le_bperm σ)

lemma alt_lim {u : ℝ} (hu : 0 < u) (h : sinh (2*u) - 2*u = 1) :
    Tendsto (fun n : ℕ => beta (alt n) / (n : ℝ≥0∞) ^ 2) atTop (𝓝 (ENNReal.ofReal (cosh u ^ 2 / 4))) := by
  have h1 := ((tend_S hu h).pow 2)
  rw [show (cosh u / 2)^2 = cosh u ^2 / 4 by ring] at h1
  refine (ENNReal.tendsto_ofReal h1).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [beta_alt, div_pow, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow hn'.le,
    ENNReal.ofReal_natCast]

theorem solution : Statement := by
  obtain ⟨u, hu, h⟩ := ex_u
  have hn := obj_num hu h
  refine ⟨cosh u ^ 2 / 4, ⟨obj_min hu h, ?_, alt_lim hu h⟩, ?_, alt_min⟩
  · rw [abs_lt]; constructor <;> linarith
  · have e : ∀ k : ℕ, (⨅ σ : Equiv.Perm (Fin k), beta σ) = beta (alt k) := fun k =>
      le_antisymm (iInf_le _ _) (le_iInf fun σ => alt_min k σ)
    simp_rw [e]
    exact alt_lim hu h

end Swarm
